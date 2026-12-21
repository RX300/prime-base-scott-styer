import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The case where the second power of two is four

This supplies the needed exclusion in Le–Scott–Styer (2024), Proposition 4.1.
The final step is an elementary Jacobi-symbol argument. It avoids a separate
appeal to the representation criterion for quartic residuacity of two.
-/

namespace ScottStyer
open scoped NumberTheorySymbols

private lemma two_symbol_five {p : ℕ} (hp : p % 8 = 5) :
    J(2 | p) = -1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hp, show p % 2 ≠ 0 by omega]

private lemma two_symbol_one {p : ℕ} (hp : p % 8 = 1) :
    J(2 | p) = 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hp, show p % 2 ≠ 0 by omega]

private theorem twoPower {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ZMod p) ^ (p/2) = (J(a | p) : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]

/-- Modulo p, the equality (2^(2R))^z = 4 forces R odd. -/
private theorem half_odd {p R z : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (eq : ((2 : ZMod p)^(2*R))^z = 4) : Odd R := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨by omega⟩
  have e : (2 : ZMod p)^(p/2) = -1 := by
    simpa [two_symbol_five hp8] using (twoPower (p := p) 2)
  let m := p/4
  have em : 2*m = p/2 := by dsimp [m]; omega
  have h : ((2 : ZMod p)^(p/2))^(R*z) = (2 : ZMod p)^(p/2) := by
    calc
      _ = (((2 : ZMod p)^(2*R))^z)^m := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← em]
        ring
      _ = (2 : ZMod p)^(p/2) := by rw [eq, ← em, pow_mul]; norm_num
  rw [e] at h
  have ho := (neg_one_pow_eq_neg_one_iff_odd (n := R*z)
    (ZMod.neg_one_ne_one (n := p))).mp h
  exact (Nat.odd_mul.mp ho).1

/-- If d were even, q would be zero modulo five. -/
private lemma d_odd {p q R d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hR : Odd R)
    (eq : q = 2^(2*R) + p^(2*d)) : Odd d := by
  by_contra h
  obtain ⟨w, hw⟩ : Even d := Nat.not_odd_iff_even.mp h
  have hp0 : (p : ZMod 5) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Nat.prime_five hp]
    exact Ne.symm hp5
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h4 : (p : ZMod 5)^4 = 1 := ZMod.pow_card_sub_one_eq_one hp0
  have h1 : (p : ZMod 5)^(2*d) = 1 := by
    rw [show 2*d = 4*w by omega, pow_mul, h4, one_pow]
  have h2 : (2 : ZMod 5)^(2*R) = -1 := by
    rw [pow_mul, show (2 : ZMod 5)^2 = -1 by decide, hR.neg_one_pow]
  have hq0 : (q : ZMod 5) = 0 := by
    rw [eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h1, h2, neg_add_cancel]
  rw [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Nat.prime_five hq] at hq0
  exact hq5 hq0.symm

/-- Quadratic reciprocity with the odd number L = u + 2^R.
There is no primality requirement on L. -/
private lemma diagonal_symbol {u q R : ℕ} (hq8 : q % 8 = 1)
    (hu8 : u % 8 = 5) (hr : 3 ≤ R) (eq : q = (2^R)^2 + u^2) :
    J(((u + 2^R : ℕ) : ℤ) | q) = -1 := by
  let L := u + 2^R
  have hd : 8 ∣ (2:ℕ)^R := pow_dvd_pow 2 hr
  have hl : L % 8 = 5 := by
    dsimp [L]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, hu8]
  have ho : Odd L := Nat.odd_iff.mpr (by omega)
  have hq4 : q % 4 = 1 := by omega
  have hm : (q : ZMod L) = (2 : ZMod L)^(2*R+1) := by
    have h : (u : ZMod L) + 2^R = 0 := by
      have h0 : ((u + 2^R : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
      push_cast at h0
      exact h0
    have hu := eq_neg_of_add_eq_zero_left h
    rw [eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        hu, pow_succ 2 (2*R), mul_comm 2 R, pow_mul]
    ring
  have hmod : (q : ℤ) % (L : ℤ) = (2 : ℤ)^(2*R+1) % (L : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ L).mp
    push_cast
    exact hm
  change J((L : ℤ) | q) = -1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho hq4, jacobiSym.mod_left' hmod,
    jacobiSym.pow_left, two_symbol_five hl, (show Odd (2*R+1) from ⟨R,rfl⟩).neg_one_pow]

/-- In the other direction, the second equation makes the same
Jacobi symbol positive, as can be seen by raising its square to a power. -/
private lemma clash {p q R d t : ℕ} (hq : q.Prime) (hq8 : q % 8 = 1)
    (hqbig : 2 < q) (hR : Odd R) (ht : Odd t)
    (eq : q = 2^(2*R) + p^(2*d)) (htq : (p : ZMod q)^t = -4)
    (hj : J(((p^d + 2^R : ℕ) : ℤ) | q) = -1) : False := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨hqbig⟩
  let m := q/4
  have hm : 2*m = q/2 := by dsimp [m]; omega
  have hme : Even m := Nat.even_iff.mpr (by dsimp [m]; omega)
  have two : (2 : ZMod q)^(2*m) = 1 := by
    rw [hm]
    simpa [two_symbol_one hq8] using (twoPower (p := q) 2)
  have h4 : (-4 : ZMod q)^m = 1 := by
    rw [hme.neg_pow, show (4 : ZMod q) = 2^2 by norm_num, ← pow_mul, two]
  have hu : ((p : ZMod q)^d)^(t*m) = 1 := by
    rw [← pow_mul, show d*(t*m) = t*m*d by ring, pow_mul, pow_mul, htq, h4, one_pow]
  have h2 : ((2 : ZMod q)^(R+1))^(t*m) = 1 := by
    obtain ⟨s, hs⟩ := hR
    rw [← pow_mul, show (R+1)*(t*m) = 2*m*((s+1)*t) by rw [hs]; ring,
      pow_mul, two, one_pow]
  have hh : (2 : ZMod q)^(2*R) + (p : ZMod q)^(2*d) = 0 := by
    simpa using congrArg (fun n : ℕ => (n : ZMod q)) eq.symm
  have diag : ((p : ZMod q)^d + 2^R)^2 = 2^(R+1) * (p : ZMod q)^d := by
    rw [mul_comm 2 R, mul_comm 2 d, pow_mul, pow_mul] at hh
    rw [pow_succ]
    linear_combination hh
  have hsym : ((p : ZMod q)^d + 2^R)^(q/2) = -1 := by
    have h := twoPower (p := q) ((p^d + 2^R : ℕ) : ℤ)
    rw [hj] at h
    push_cast at h
    exact h
  have hh' : (-1 : ZMod q) = 1 := by
    calc
      (-1 : ZMod q) = (-1 : ZMod q)^t := ht.neg_one_pow.symm
      _ = (((p : ZMod q)^d + 2^R)^2)^(t*m) := by
        rw [← hsym, ← pow_mul, ← pow_mul, ← hm, show 2*m*t = 2*(t*m) by ring]
      _ = 1 := by rw [diag, mul_pow, h2, hu, one_mul]
  exact ZMod.neg_one_ne_one hh'

/-- The x = 2 branch. The old congruence restrictions are used only to
select the two residue classes in the hypotheses. -/
theorem exclude_four {p q R d t z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 1) (hp5 : p ≠ 5)
    (hr : 0 < R) (hd : 0 < d) (ht : Odd t) (hz : 0 < z)
    (eq : q = 2^(2*R) + p^(2*d)) (eq' : 2^2 + p^t = q^z) : False := by
  have eqp : (q : ZMod p) = 2^(2*R) := by
    have h : (p : ZMod p)^(2*d) = 0 := by
      rw [ZMod.natCast_self, zero_pow (by omega)]
    have he := congrArg (fun n : ℕ => (n : ZMod p)) eq
    push_cast at he
    rwa [h, add_zero] at he
  have hmod : ((2 : ZMod p)^(2*R))^z = 4 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) eq'.symm
    push_cast at h
    rw [eqp, ZMod.natCast_self, zero_pow (show t ≠ 0 by have := Nat.odd_iff.mp ht; omega),
        add_zero] at h
    exact h
  have hR := half_odd hp hp8 hmod
  have hD := d_odd hp hq hp5 (by omega) hR eq
  have hu : p^d % 8 = 5 := by
    obtain ⟨s, hs⟩ := hD
    have hm : p ≡ 5 [MOD 8] := hp8
    have hm2 : p^2 ≡ 1 [MOD 8] := (hm.pow 2).trans (by decide)
    rw [hs, pow_succ, pow_mul]
    have hrs := (hm2.pow s).mul hm
    rw [one_pow, one_mul] at hrs
    exact hrs
  have eqsq : q = (2^R)^2 + (p^d)^2 := by
    rw [eq, mul_comm 2 R, mul_comm 2 d, pow_mul, pow_mul]
  have hr3 : 3 ≤ R := by
    have ho := Nat.odd_iff.mp hR
    by_contra! bad
    have h1 : R = 1 := by omega
    have h := congrArg (· % 8) eqsq
    rw [Nat.add_mod, Nat.pow_mod (p^d), hu, h1, hq8] at h
    norm_num at h
  have hh : (p : ZMod q)^t = -4 := by
    have h := congrArg (fun n : ℕ => (n : ZMod q)) eq'
    push_cast at h
    rw [ZMod.natCast_self, zero_pow hz.ne'] at h
    exact eq_neg_of_add_eq_zero_right h
  exact clash hq hq8 (by have := hq.one_lt; omega) hR ht eq hh
    (diagonal_symbol hq8 hu hr3 eqsq)

end ScottStyer
