import ScottStyer.Statement
import ScottStyer.Exceptions
import ScottStyer.Cube
import ScottStyer.Four
import ScottStyer.PowerGap

/-!
# The previously open case

The external reduction is isolated as a proposition below. In particular,
no size threshold from the computational part of Le–Styer is assumed.
-/

namespace ScottStyer
open OAI.NumberTheory.Beal.Cyclic

/-- The two solutions asserted outside the list by Le–Styer (2023),
Theorems 1.4, 1.5 and Corollary 1.6. The exponent of q in the first
solution is one. The even exponents there are written 2R and 2d. -/
def Candidate (p q : ℕ) : Prop :=
  p % 12 = 1 ∧ q % 12 = 5 ∧ (p % 24 = 1 → q % 24 = 17) ∧
  ∃ R d x t z : ℕ, 0 < R ∧ 0 < d ∧ 0 < x ∧ Odd t ∧ 1 < z ∧
    q = 2^(2*R) + p^(2*d) ∧ 2^x + p^t = q^z

/-- A paper input, not an axiom declaration. Only the forward
structural implication is used. -/
def LeStyer2023 : Prop :=
  ∀ a b c : ℕ, Bases a b c → Multiple a b c → ¬ Six a b c →
    a = 2 ∧ Candidate b c

private lemma modThree {p q x t z : ℕ} (hp : p % 12 = 1) (hq : q % 12 = 5)
    (e : 2^x + p^t = q^z) : Even x ∧ Odd z := by
  have hp' : (p : ZMod 3) = 1 := by
    exact (ZMod.natCast_eq_natCast_iff' p 1 3).mpr (by omega) |>.trans Nat.cast_one
  have hq' : (q : ZMod 3) = -1 := by
    have h : (q : ZMod 3) = ((2 : ℕ) : ZMod 3) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    exact h.trans (by decide)
  have h := congrArg (fun n : ℕ => (n : ZMod 3)) e
  push_cast at h
  rw [hp', hq', one_pow, show (2 : ZMod 3) = -1 by decide] at h
  rcases Nat.even_or_odd x with hx|hx <;> rcases Nat.even_or_odd z with hz|hz
  · rw [hx.neg_one_pow, hz.neg_one_pow] at h
    exact absurd h (by decide)
  · exact ⟨hx,hz⟩
  · rw [hx.neg_one_pow, hz.neg_one_pow] at h
    exact absurd h (by decide)
  · rw [hx.neg_one_pow, hz.neg_one_pow] at h
    exact absurd h (by decide)

private lemma oddPowerEight {a m : ℕ} (ha : Odd a) (hm : Odd m) :
    a^m % 8 = a % 8 := by
  have h2 : a^2 ≡ 1 [MOD 8] := by
    have h := Nat.odd_iff.mp ha
    change a^2 % 8 = 1 % 8
    rw [Nat.pow_mod]
    rcases (show a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 by omega)
      with h'|h'|h'|h' <;> rw [h']
  obtain ⟨j, e⟩ := hm
  rw [e, pow_succ, pow_mul]
  have h := (h2.pow j).mul_right a
  rw [one_pow, one_mul] at h
  exact h

/-- A simultaneous obstruction that does not require prime bases.
It is also useful if one starts with the stronger 2024 reduction. -/
theorem no_even_system_of_inputs (hb : CommonPrime) (hg : Global Shape.Local)
    {p q R d x t z : ℕ} (hp : 1 < p) (hop : Odd p)
    (hr : 0 < R) (hd : 0 < d) (hx : 4 ≤ x) (he : Even x)
    (ht : Odd t) (hz : 3 ≤ z) (hoz : Odd z)
    (e₁ : q = 2^(2*R) + p^(2*d)) (e₂ : 2^x + p^t = q^z) : False := by
  have hpq : p^2 < q := by
    rw [e₁]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ 2*d))
      (Nat.lt_add_of_pos_left (by positivity))
  have hq : 5 ≤ q :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (show 2 ≤ p from hp) 2) hpq
  have small := oneSmall hb (by decide : 0 < 2) (by omega) (by omega)
    hop.coprime_two_left e₂
  have ot := Nat.odd_iff.mp ht
  have oz := Nat.odd_iff.mp hoz
  rw [show t = 1 by omega, pow_one] at e₂
  rcases (show z = 3 ∨ 5 ≤ z by omega) with rfl | h
  · exact exclude_cube hp hop (by omega) hd he e₁ e₂
  · exact exclude_high hg (by omega) hop hq hpq he h e₂

theorem no_candidate_of_inputs (hb : CommonPrime) (hg : Global Shape.Local)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (cand : Candidate p q) : False := by
  obtain ⟨hp12,hq12,h24,R,d,x,t,z,hr,hd,hx,ht,hz,e₁,e₂⟩ := cand
  obtain ⟨he,ho⟩ := modThree hp12 hq12 e₂
  have hop : Odd p := Nat.odd_iff.mpr (by omega)
  have hoq : Odd q := Nat.odd_iff.mpr (by omega)
  have ex := Nat.even_iff.mp he
  have oz := Nat.odd_iff.mp ho
  by_cases h : x = 2
  · subst x
    have hmod := congrArg (· % 8) e₂
    rw [Nat.add_mod, oddPowerEight hop ht, oddPowerEight hoq ho] at hmod
    norm_num at hmod
    have hp8 : p % 8 = 5 := by
      by_contra h'
      have hq24 := h24 (by omega)
      omega
    have hq8 : q % 8 = 1 := by omega
    exact exclude_four hp hq hp8 hq8 (by omega) hr hd ht (by omega) e₁ e₂
  · exact no_even_system_of_inputs hb hg hp.one_lt hop hr hd (by omega)
      he ht (by omega) ho e₁ e₂

theorem assemble (hb : CommonPrime) (hg : Global Shape.Local)
    (old : LeStyer2023) : PrimeBaseConjecture := by
  intro a b c bases
  refine ⟨⟨?_, Exceptions.multiple⟩, Exceptions.correct hb⟩
  intro many
  by_contra outside
  exact no_candidate_of_inputs hb hg bases.pb bases.pc (old a b c bases many outside).2

end ScottStyer
