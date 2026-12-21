"""Independent elementary checks. Python 3.10+, standard library, exact integers."""
from __future__ import annotations
from fractions import Fraction as F
from itertools import product
from math import gcd

CASES = {
    (2, 3, 5): ([(1, 1, 1), (4, 2, 2)], (6, 2, 1, 16)),
    (2, 3, 11): ([(1, 2, 1), (3, 1, 1)], (5, 2, 12, 4)),
    (2, 5, 3): ([(1, 2, 3), (2, 1, 2)], (54, 18, 2, 4)),
    (2, 7, 3): ([(1, 1, 2), (5, 2, 4)], (18, 1, 2, 16)),
    (3, 5, 2): ([(1, 1, 3), (1, 3, 7), (3, 1, 5)], (64, 1, 16, 2)),
    (3, 13, 2): ([(1, 1, 4), (5, 1, 8)], (40, 1, 256, 2)),
}


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def constants():
    """Check the short and long rates without floating point or radicals."""
    i, j = F("0.29906"), F("0.11453")
    for M, w, lam in [(11, i, F(4, 3)), (5, j, F(12))]:
        require(2*w <= 1-F(2, M), M)
        # sigma = log(lam)/4; the score condition raised to power 8
        require(lam*(1+3*w)**8 < 2**8*(1-F(4, M*M))**4, M)
    # log(2) = 2*atanh(1/3), with a geometric upper bound for the tail.
    lo = sum(F(2, (2*k+1)*3**(2*k+1)) for k in range(10))
    hi = lo + F(2, 21 * 3**21)*F(9, 8)
    require(F(".6931471803") < lo < hi < F(".6931471808"), "log 2")
    # overhead = max(log(6), 31/3 log(2)-4.83), log(6) < 3 log(2)
    require(max(3*hi, F(31, 3)*hi-F("4.83")) < F("2.333"), "overhead")
    margin = i+j-F(2, 30)-F(1, 3)
    require(margin == F(".01359"), margin)
    require(187*margin > F("2.333")+i*hi and 271*lo > 187, "cutoff")
    print("Exact rates, overhead and logarithmic cutoff verified.")


def root(a, z):
    """Binary subdivision, independent of the Lean bit-greedy witness."""
    low, high = 0, 1 << ((a.bit_length()+z-1)//z)
    while high-low > 1:
        mid = (low+high)//2
        if mid**z <= a:
            low = mid
        else:
            high = mid
    return low


def gaps():
    count = 0
    for n in range(5, 136):
        a = 4**n
        for z in range(5, n+1):
            r = root(a, z)
            require(r**z <= a and (r+1)**z >= a+r+1, (n, z, r))
            count += 1
    require(count == 8646, count)
    print(f"Verified {count} brackets for powers above 4^n.")


def exception_checks():
    total = 0
    for (a, b, c), (wanted, periods) in CASES.items():
        mods = []
        for (u, f), k in zip([(b, a), (b, a*a), (a, b), (a, b*b)], periods):
            l = 16 if k == 256 else k
            m = gcd(u**9*(u**k-1), c**9*(c**l-1))
            require(m > 1 and pow(u, 9+k, m) == pow(u, 9, m)
                    and pow(c, 9+l, m) == pow(c, 9, m), (u, f, m))
            left = {(pow(u, i, m)+f) % m for i in range(9, 9+k)}
            right = {pow(c, i, m) for i in range(9, 9+l)}
            require(left.isdisjoint(right), (u, c, f, k))
            mods.append(m)
        # Recheck a larger box than the proof needs.
        z_of = {c**z: z for z in range(1, 101)}
        found = [(x, y, z_of[a**x+b**y]) for x, y in product(range(1, 101), repeat=2)
                 if a**x+b**y in z_of]
        require(found == wanted, (a, b, c, found))
        print((a, b, c), "tail moduli", mods, "solutions", found)
        total += len(found)
    require(total == 13 and 2*13**8 < 2**31, total)
    print("Verified 24 periodic exclusions and 13 listed solutions.")


def cube_polynomials():
    # Bivariate exact arithmetic via evaluation on a 4 by 6 grid, then
    # finite differences. Both polynomials have degree at most (3,5)
    # after cancellation. Enlarge the grid to the unexpanded bounds
    # (6,10), so the check does not assume those cancellations.
    def gaps_at(s, t):
        h, k = 2*(s+2), t+1
        a = 1+h*k
        D = 4*k*k
        L = D*a**3+6*k*k*a*h+3*k*(s+2)-2
        return D**2*((a*a+h)**3-a)-L**2, (L+1)**2-D**2*(a*a+h)**3

    def diffs(xs):
        while xs:
            yield xs[0]
            xs = [y-x for x, y in zip(xs, xs[1:])]

    for side in range(2):
        cols = [list(diffs([gaps_at(s, t)[side] for s in range(7)]))
                for t in range(11)]
        coeffs = [list(diffs(list(row))) for row in zip(*cols)]
        require(coeffs[0][0] > 0, "constant term")
        for i, row in enumerate(coeffs):
            for j, value in enumerate(row):
                require(value >= 0 and (not value or (i <= 3 and j <= 5)),
                        (side, i, j, value))
    print("Both cube gaps have nonnegative binomial coefficients and positive constants.")


if __name__ == "__main__":
    constants()
    gaps()
    cube_polynomials()
    exception_checks()
