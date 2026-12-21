import ScottStyer.Dihedral
import ScottStyer.FiniteGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A one-sided gap above a power of two

The post-reduction proof does not need the billion-prime sieve.
The inequality works for composite odd differences as well.
-/

namespace ScottStyer
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

/-- In the range of interest the loss is at most H/15. -/
private theorem closeBound {p q x z : ℕ}
    (hg : Global Shape.Local) (hop : Odd p) (hp : 0 < p) (hq : 0 < q)
    (hpq : p^2 < q) (hz : 5 ≤ z) (hx : 11 ≤ x) (e : 2^x + p = q^z)
    (hhalf : q^z ≤ 2 * 2^x) :
    log ↑(q^z : ℕ) < 187 := by
  have hcop : (2^x).Coprime p := hop.coprime_two_left.pow_left x
  have prim : PrimitiveSum (2^x) (q^z) p :=
    ⟨by positivity, by positivity, hp, by rw [← e]; exact Nat.coprime_self_add_right.mpr hcop,
      by rw [← e]; exact Nat.coprime_add_self_left.mpr hcop, hcop, .inr (.inl e.symm)⟩
  have bound := oddDifferenceBound hg prim .eleven .five
    ((Full.pow (by decide : 0 < 2) x).mono hx) ((Full.pow hq z).mono hz) hop
  have hmax : max (2^x) (max (q^z) p) = q^z :=
    by rw [max_eq_left (show p ≤ q^z by omega), max_eq_right (by omega)]
  rw [logHt, hmax] at bound
  have closeness : log ↑(q^z : ℕ) ≤ log 2 + log ↑(2^x : ℕ) := by
    have h := log_le_log (x := ((q^z : ℕ) : ℝ)) (y := ((2 * 2^x : ℕ) : ℝ))
      (by positivity) (by exact_mod_cast hhalf)
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at h
    exact h
  have p10 : p^10 ≤ q^z := by
    calc
      p^10 = (p^2)^5 := by rw [← pow_mul]
      _ ≤ q^5 := Nat.pow_le_pow_left hpq.le _
      _ ≤ q^z := Nat.pow_le_pow_right hq hz
  have small : 10 * log p ≤ log ↑(q^z : ℕ) := by
    have h := log_le_log (x := ((p^10 : ℕ) : ℝ)) (y := ((q^z : ℕ) : ℝ))
      (by positivity) (by exact_mod_cast p10)
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h
    exact h
  rcases le_total (log ↑(q^z : ℕ) / 3) 10 with h|h
  · linarith only [h]
  rw [max_eq_left h] at bound
  linarith only [bound, closeness, small, Real.log_two_lt_d9]

set_option exponentiation.threshold 300 in
/-- If q ≥ 5, z ≥ 5 and x is even, the gap from 2^x up to q^z
cannot be a positive odd number smaller than sqrt(q). -/
theorem exclude_high {p q x z : ℕ} (hg : Global Shape.Local)
    (hp : 0 < p) (hop : Odd p) (hq : 5 ≤ q) (hpq : p^2 < q)
    (hx : Even x) (hz : 5 ≤ z) (e : 2^x + p = q^z) : False := by
  have hpq' : p < q := (le_self_pow hp (by decide : (2:ℕ) ≠ 0)).trans_lt hpq
  have hq0 : 0 < q := by omega
  have hq2 : 2*q ≤ q^z := by
    calc
      2*q ≤ q*q := Nat.mul_le_mul_right q (by omega)
      _ = q^2 := (sq q).symm
      _ ≤ q^z := Nat.pow_le_pow_right hq0 (by omega)
  have hh : q^z ≤ 2 * 2^x := by omega
  have hzx : 2*z ≤ x := by
    have ht : 2^(2*z) < (2:ℕ)^(x+1) := by
      rw [pow_mul, pow_succ 2 x, mul_comm (2^x)]
      exact (Nat.pow_lt_pow_left (show 2^2 < q by omega) (show z ≠ 0 by omega)).trans_le hh
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht)
  by_cases hs : x ≤ 270
  · exact FiniteGap.exclude hp hpq' hx hs hz hzx e
  have big : 2^271 ≤ q^z := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 271 ≤ x by omega)).trans (by omega)
  have upper := closeBound hg hop hp hq0 hpq hz (by omega) e hh
  have lower := log_le_log (x := ((2^271 : ℕ) : ℝ)) (y := ((q^z : ℕ) : ℝ))
    (by positivity) (by exact_mod_cast big)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_ofNat] at lower
  linarith only [upper, lower, Real.log_two_gt_d9]

end ScottStyer
