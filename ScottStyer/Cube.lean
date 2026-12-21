import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A gap below the cube of a near-square

If a = 1 mod h, h even and h ≥ 4, the interval
[(a² + h)³ − a, (a² + h)³] contains no square for a > 1.
Scale the candidate square root by 4k², where k = (a−1)/h.
Both strict inequalities reduce to polynomials with positive coefficients.
-/

namespace ScottStyer

/-- The certificate uses only two nonnegative parameters.
The substitutions are h = 2(s+2), k = t+1. -/
private theorem bracket (s t : ℕ) :
    let h : ℤ := 2 * ((s : ℤ) + 2)
    let k : ℤ := (t : ℤ) + 1
    let a := 1 + h * k
    let q := a^2 + h
    let d := 4 * k^2
    let l := d * a^3 + 6 * k^2 * a * h + 3 * k * ((s : ℤ)+2) - 2
    0 ≤ l ∧ l^2 < d^2 * (q^3 - a) ∧ d^2 * q^3 < (l+1)^2 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · ring_nf
    positivity
  · rw [← sub_pos]
    ring_nf
    positivity
  · rw [← sub_pos]
    ring_nf
    positivity

/-- No primality or power-of-two condition is needed for this gap. -/
theorem cube_gap {a h u : ℕ} (ha : 1 < a) (hh : 4 ≤ h) (he : Even h)
    (hc : a ≡ 1 [MOD h]) (lo : (a^2 + h)^3 ≤ u^2 + a) (hi : u^2 ≤ (a^2 + h)^3) :
    False := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add ha.le).mp hc.symm
  obtain ⟨v, hv⟩ := he
  obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := by
    cases k with
    | zero => simp at hk; omega
    | succ t => exact ⟨t, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v = s + 2 := ⟨v-2, by omega⟩
  let d : ℤ := 4 * (k : ℤ)^2
  let l : ℤ := d * (a : ℤ)^3 + 6 * (k : ℤ)^2 * a * h + 3 * (k : ℤ) * v - 2
  have hb : 0 ≤ l ∧ l^2 < d^2 * ((((a : ℤ)^2 + h)^3) - a) ∧
      d^2 * (((a : ℤ)^2 + h)^3) < (l+1)^2 := by
    have hb := bracket s t
    have hhs : h = 2 * (s + 2) := by omega
    dsimp [l, d]
    rw [hk, hhs, ht, hs]
    push_cast
    exact hb
  obtain ⟨hl, hlower, hupper⟩ := hb
  have low : (((a : ℤ)^2 + h)^3) ≤ (u : ℤ)^2 + a := by exact_mod_cast lo
  have high : (u : ℤ)^2 ≤ (((a : ℤ)^2 + h)^3) := by exact_mod_cast hi
  have hdu : 0 ≤ d * (u : ℤ) := by unfold d; positivity
  have left : l^2 < (d * (u : ℤ))^2 := by
    rw [mul_pow]
    exact hlower.trans_le (mul_le_mul_of_nonneg_left (by linarith only [low]) (sq_nonneg d))
  have right : (d * (u : ℤ))^2 < (l+1)^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left high (sq_nonneg d)).trans_lt hupper
  have h₁ : l < d * (u : ℤ) := by nlinarith only [left, hdu, hl]
  have h₂ : d * (u : ℤ) < l + 1 := by nlinarith only [right, hdu, hl]
  omega

/-- The odd geometric sum has an odd number of odd summands. -/
private lemma odd_geom {p : ℕ} (hp : Odd p) (m : ℕ) :
    ∃ g : ℕ, Odd g ∧ p^(2*m+1) + g = 1 + p*g := by
  induction m with
  | zero => exact ⟨1, by decide, by ring⟩
  | succ m ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨g + p^(2*m+1) * (p+1), hg.add_even ((hp.add_odd (by decide : Odd 1)).mul_left _), ?_⟩
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, pow_add]
    nlinarith only [he]

/-- An odd power is injective at 1 among odd residues modulo a power of 2. -/
theorem dyadic_odd_root {p r m : ℕ} (hp : Odd p) (hm : Odd m)
    (hc : p^m ≡ 1 [MOD 2^r]) : p ≡ 1 [MOD 2^r] := by
  obtain ⟨j, rfl⟩ := hm
  obtain ⟨g, hg, he⟩ := odd_geom hp j
  have h : 1 + p*g ≡ 1 + g [MOD 2^r] := by
    rw [← he]
    exact hc.add_right g
  apply Nat.ModEq.cancel_right_of_coprime (hg.coprime_two_left.pow_left r).gcd_eq_one
  simpa only [one_mul] using h.add_left_cancel' 1

/-- A square cannot occur as the second power-of-two summand in the cubic case. -/
theorem exclude_cube {p q r d x : ℕ} (hp : 1 < p) (hop : Odd p)
    (hr : 2 ≤ r) (hd : 0 < d) (hx : Even x) (hq : q = 2^r + p^(2*d))
    (hs : 2^x + p = q^3) : False := by
  have hap : p ≤ p^d := le_self_pow hp.le hd.ne'
  have hbp : p ≤ p^(2*d) := le_self_pow hp.le (by omega)
  have qpos : 1 ≤ q := by change 0 < q; rw [hq]; positivity
  have hrx : r ≤ x := by
    by_contra! bad
    have h := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    have hq3 : q ≤ q^3 := le_self_pow qpos (by decide)
    omega
  have hmod : p^(2*d*3) ≡ p [MOD 2^r] := by
    rw [pow_mul]
    have m₁ : q ≡ p^(2*d) [MOD 2^r] := hq ▸ Nat.add_modEq_left
    have m₂ : 2^x ≡ 0 [MOD 2^r] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hrx)
    exact (m₁.pow 3).symm.trans (by rw [← hs]; simpa using m₂.add_right p)
  obtain ⟨j, hj⟩ : ∃ j, 2*d*3 = 2*j+1+1 := ⟨3*d-1, by omega⟩
  rw [hj, pow_succ] at hmod
  have hc : p^(2*j+1) ≡ 1 [MOD 2^r] := by
    apply Nat.ModEq.cancel_right_of_coprime (hop.coprime_two_left.pow_left r).gcd_eq_one
    simpa only [one_mul] using hmod
  have h1 := dyadic_odd_root hop (show Odd (2*j+1) from ⟨j, rfl⟩) hc
  have h2 : p^d ≡ 1 [MOD 2^r] := by simpa using h1.pow d
  have he : Even (2^r : ℕ) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have h4 : 4 ≤ (2^r : ℕ) := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  obtain ⟨v, rfl⟩ := hx
  rw [pow_add, ← sq] at hs
  have hq' : q = (p^d)^2 + 2^r := by rw [hq, mul_comm 2 d, pow_mul, add_comm]
  rw [hq'] at hs
  exact cube_gap (u := 2^v) (hp.trans_le hap) h4 he h2 (by omega) (by omega)

end ScottStyer
