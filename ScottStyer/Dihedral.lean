/-
Derived from OpenAI, OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean
at 25d68c071b4859f800ddbe07a3d51f37830104d2. Apache-2.0, see notices/OpenAI-Apache-2.0.txt.
Changes: replace 3-fullness of the odd third term by an explicit local
debit, sum that debit in the global comparison and expose a new theorem.
-/
module

public import OAI.NumberTheory.Beal.Cyclic.DegreeSix
public import OAI.NumberTheory.Beal.Cyclic.Global
public import OAI.NumberTheory.Beal.Cyclic.Local
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Cyclic.Shape
import OAI.NumberTheory.Beal.Jets.Peel
import Mathlib.Tactic.LinearCombination

/-!
# Degree-six spectral comparison with an arbitrary odd difference

The local debit covers primes of order one or two in C. We use the
cyclic comparison with band parameter 4, not a numerical translation
between that theorem and the differently normalized paper estimates.
-/

noncomputable section
namespace ScottStyer
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open DegreeSix Shape Real

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

/-- Inactive primes dividing an odd difference. The factor 2/3 is
sharp for the displayed inactive-score estimate at multiplicity one. -/
private lemma paid {r t : PadicAlgCl p.val} {α β : ℝ}
    (h : JExact (r/t) (α-β) (α-β-1))
    (hr : VExact p.val r α) (ht : VExact p.val t β)
    (hpos : 1 ≤ α + β) (hmin : min α β = 0) :
    At p r t (-(2/3)*(α+β)) := by
  rw [At, padMin, hr.padVal, ht.padVal, hmin, mul_zero, sub_zero]
  have hab : |α-β| = α+β := by
    rcases le_total α β with hle|hle
    · rw [min_eq_left hle] at hmin
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    · rw [min_eq_right hle] at hmin
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
  refine ⟨.inactive h (by norm_num) ?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  rw [wild_hex, hab, show (hex.n : ℝ) = 3 by norm_num [n]]
  apply le_min <;> linarith

/-- The two square-root factors have orders (m,0) or (0,m) at an odd
prime of order m in their difference of squares. -/
private lemma difference {x y : PadicAlgCl p.val} {m : ℝ} (hp : p.val ≠ 2)
    (hm : 1 ≤ m) (hc : JExact (y^2 - x^2) m (m-1)) (hx : JExact x 0 (0-1)) :
    At p (y+x) (y-x) (-(2/3)*m) := by
  have tw : VExact p.val (2 : PadicAlgCl p.val) 0 := by simpa [hp] using (VExact.two (p := p.val))
  rcases hc.peel_sq hx tw (by linarith) (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · simpa using paid (ha.div_loss hb) ha.val hb.val (by linarith)
      (min_eq_left (by linarith))
  · simpa using paid (ha.div_loss hb) ha.val hb.val (by linarith)
      (min_eq_right (by linarith))

private lemma localBound {x y : PadicAlgCl p.val} {X Y : ℤ}
    (h : PrimitiveSum A J C) (hi : ShortWeight a i) (hj : LongWeight b j)
    (fa : Full a A) (fj : Full b J) (fc : Odd C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    At p (y+x) (y-x)
      (i * A.factorization p.val + j * J.factorization p.val - 2/3 * C.factorization p.val) := by
  have hs := short hi
  have hl := long hj
  have ha := input hX h.a_pos fa hs.1 hx
  have hb := input hY h.b_pos fj hl.1 hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  have zero {N K : ℕ} (hK : p.val ∣ K) (hp : K.Coprime N) : N.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hn
    exact p.property.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd hK hn)
  by_cases pc : p.val ∣ C
  · rw [zero pc h.ac.symm, Nat.cast_zero] at ha ⊢
    rw [zero pc h.bc.symm, Nat.cast_zero, mul_zero, mul_zero, add_zero, zero_sub, ← neg_mul]
    have hp : p.val ≠ 2 := by
      intro eq
      rw [eq] at pc
      exact (Nat.not_even_iff_odd.mpr fc) (even_iff_two_dvd.mpr pc)
    have hm : 1 ≤ C.factorization p.val :=
      p.property.factorization_pos_of_dvd h.c_pos.ne' pc
    apply difference hp (by exact_mod_cast hm) hc
    have hx' : VExact p.val x 0 := by simpa using ha.jet.val
    exact (ha.bound.exact hx').mono (by linarith [w_bounds p])
  -- Away from C, the short and long branches are unchanged.
  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, mul_zero, sub_zero]
  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, sq_sub_sq] at hc
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have ht'' := ht'.exact ht
  have near := ha.two_div ht''
  rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
  by_cases pa : p.val ∣ A
  · rw [zero pa h.ab, Nat.cast_zero, mul_zero, add_zero]
    exact active hs (by exact_mod_cast fa _ p.property pa)
      (near.mono le_rfl (le_max_right ..)) hr ht
  by_cases pj : p.val ∣ J
  · rw [zero pj h.ab.symm, Nat.cast_zero, mul_zero, zero_add]
    apply active hl (by exact_mod_cast fj _ p.property pj) _ hr ht
    change JBound ((y+x)/(y-x) - -1) _ _
    rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact (hb.two_div ht'').mono le_rfl (le_max_right ..)
  rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near ⊢
  rw [Nat.factorization_eq_zero_of_not_dvd pj, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  apply inactive _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [sub_zero, sub_zero]
  exact jet.exact (by simpa using hr.div ht)

/-- The ATG input is kept explicit in this lemma. The final application
supplies it by the upstream proof of the spectral inequality. -/
public theorem oddDifferenceBound (hg : Global Shape.Local) (h : PrimitiveSum A J C)
    (hi : ShortWeight a i) (hj : LongWeight b j)
    (fa : Full a A) (fj : Full b J) (fc : Odd C) :
    i * log A + j * log J - 2/3 * log C ≤ max (logHt A J C / 3) 10 + 2.333 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let g (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val -
    2/3 * C.factorization p.val - hex.vd p.val
  have hs : HasPrimeSum g (i * log A + j * log J - 2/3 * log C - log 3 / 2) :=
    ((((HasPrimeSum.factorization A).const_mul i).add
      ((HasPrimeSum.factorization J).const_mul j)).sub
      ((HasPrimeSum.factorization C).const_mul (2/3))).sub (HasPrimeSum.three.div_const 2)
  have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let L := max (logHt A J C / 3) 10
  have hb : primeSum g ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ g cap hω stable avoid
      (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
      exact localBound h hi hj fa fj fc hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
    · have : 10 ≤ L := le_max_right ..
      rw [hc.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  change _ ≤ L + _
  linear_combination hb + overhead

end ScottStyer
