"""Fetch and verify only the upstream Lean modules needed for this proof."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / ".deps" / "oai"
REV = "25d68c071b4859f800ddbe07a3d51f37830104d2"
URL = "https://github.com/openai/math.git"
DIGEST = "7884c93ed6cb39ceede9f9f29a80b53e24e662248332775c337dadbbcf15a734"


def paths() -> list[str]:
    names = (ROOT / "tools" / "oai-modules.txt").read_text(encoding="utf-8").splitlines()
    if (len(names) != 924 or names != sorted(set(names))
            or not all(re.fullmatch(r"OAI(?:\.\w+)+", n) for n in names)):
        raise ValueError("unexpected module manifest")
    return [n.replace(".", "/") + ".lean" for n in names]


def check(directory: Path) -> None:
    expected = paths()
    found = sorted(p.relative_to(directory).as_posix() for p in directory.rglob("*.lean"))
    if sorted(expected) != found:
        raise ValueError("unexpected or missing Lean source files in " + str(directory))
    digest = hashlib.sha256()
    for name in expected:
        data = (directory / name).read_bytes().replace(b"\r\n", b"\n")
        digest.update(name.encode("utf-8") + b"\0" + hashlib.sha256(data).digest())
    if digest.hexdigest() != DIGEST:
        raise ValueError("source digest mismatch in " + str(directory))
    print(f"Verified {len(expected)} OAI sources at {REV}\nSHA-256 {digest.hexdigest()}")


def git(repo: Path, *args: str, stdin: bytes | None = None) -> None:
    subprocess.run(["git", "-C", str(repo), "-c", "core.longpaths=true", "-c",
                    "core.autocrlf=false", *args], input=stdin, check=True)


def fetch() -> None:
    if TARGET.exists():
        check(TARGET)
        return
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    # Keeping the sparse checkout temporary ensures Lake sees exactly the
    # reviewed files, without pulling the entire 200k+ module project.
    with tempfile.TemporaryDirectory(prefix="supplier-", dir=TARGET.parent) as tmp:
        repo = Path(tmp)
        git(repo, "init", "-q")
        git(repo, "remote", "add", "origin", URL)
        git(repo, "config", "remote.origin.promisor", "true")
        git(repo, "config", "remote.origin.partialclonefilter", "blob:none")
        git(repo, "fetch", "--quiet", "--depth=1", "--no-tags", "--filter=blob:none",
            "origin", REV)
        patterns = "".join(f"/lean/{f}\n" for f in paths())
        git(repo, "sparse-checkout", "set", "--no-cone", "--stdin",
            stdin=patterns.encode("utf-8"))
        git(repo, "checkout", "--quiet", "--detach", REV)
        check(repo / "lean")
        shutil.copytree(repo / "lean", TARGET)


def cache() -> None:
    imports = set()
    files = [*(ROOT / "ScottStyer").glob("*.lean"), ROOT / "ScottStyer.lean",
             *(TARGET / name for name in paths())]
    for file in files:
        imports.update(re.findall(
            r"^[ \t]*(?:(?:public|private|meta|all) +)*import +(?:all +)?(Mathlib\.[\w.]+)",
            file.read_text(encoding="utf-8"), re.M))
    subprocess.run(["lake", "exe", "cache", "get", *sorted(imports)], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="also fetch mathlib oleans for the imports used by the project")
    args = parser.parse_args()
    fetch()
    if args.cache:
        cache()
