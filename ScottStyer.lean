import ScottStyer.Reduction
import OAI.NumberTheory.Beal.Main
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge

/-!
# Prime bases in the Scott–Styer conjecture

All analytic inputs in this file are supplied by proofs, not hypotheses.
The implication from the published 2023 structural reduction is explicit.
See verification/Audit.lean for the expanded statements and axiom report.
-/

namespace ScottStyer
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem cyclicHeight : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

theorem commonPrime : CommonPrime := OAI.NumberTheory.Beal.conjecture

/-- The new one-sided gap theorem, valid also for composite q and p. -/
theorem powerGap {p q x z : ℕ} (hp : 0 < p) (hop : Odd p) (hq : 5 ≤ q)
    (hpq : p^2 < q) (hx : Even x) (hz : 5 ≤ z) : 2^x + p ≠ q^z :=
  exclude_high cyclicHeight hp hop hq hpq hx hz

/-- The even-exponent obstruction needs no primality conditions. -/
theorem noEvenSystem {p q R d x t z : ℕ} (hp : 1 < p) (hop : Odd p)
    (hr : 0 < R) (hd : 0 < d) (hx : 4 ≤ x) (he : Even x)
    (ht : Odd t) (hz : 3 ≤ z) (hoz : Odd z)
    (e₁ : q = 2^(2*R) + p^(2*d)) : 2^x + p^t ≠ q^z :=
  no_even_system_of_inputs commonPrime cyclicHeight hp hop hr hd hx he ht hz hoz e₁

/-- No published reduction is needed for this impossibility theorem. -/
theorem noCandidate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ¬ Candidate p q :=
  no_candidate_of_inputs commonPrime cyclicHeight hp hq

/-- The full solution sets in the six exceptional cases. -/
theorem exceptionalSolutions {a b c : ℕ} (h : Six a b c) :
    Multiple a b c ∧ ∀ u : Triple, Sol a b c u ↔ u ∈ listed a b c :=
  ⟨Exceptions.multiple h, Exceptions.correct commonPrime h⟩

/-- The external theorem used by the paper is the sole explicit premise. -/
theorem primeBase (old : LeStyer2023) : PrimeBaseConjecture :=
  assemble commonPrime cyclicHeight old

end ScottStyer
