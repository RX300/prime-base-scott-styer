import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite gaps between powers

A search proposes a bracket. Only the two inequalities in 'passes'
are trusted, and Lean's kernel checks them again by evaluation.
-/

namespace ScottStyer.FiniteGap

/-- Greedy bit search. No correctness lemma is needed for the search. -/
private def probe (a z : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | i+1, r =>
    let s := r + 2^i
    probe a z i (if s^z ≤ a then s else r)

private def passes (x z : ℕ) : Bool :=
  let a := 2^x
  let r := probe a z (x/z+1) 0
  decide (r^z ≤ a) && decide (a + (r+1) ≤ (r+1)^z)

private def row (n : ℕ) : Bool :=
  (List.range (n+1)).all fun z => decide (z < 5) || passes (2*n) z

set_option maxRecDepth 2000 in
set_option maxHeartbeats 5000000 in
private theorem table : (List.range 136).all row = true := by decide +kernel

private lemma bracket {n z : ℕ} (hn : n ≤ 135) (hz : 5 ≤ z) (hz' : z ≤ n) :
    ∃ r : ℕ, r^z ≤ 2^(2*n) ∧ 2^(2*n) + (r+1) ≤ (r+1)^z := by
  have hr := List.all_eq_true.mp table n (List.mem_range.mpr (by omega))
  have hx := List.all_eq_true.mp hr z (List.mem_range.mpr (by omega))
  have h : passes (2*n) z = true := by simpa [not_lt.mpr hz] using hx
  simp [passes] at h
  exact ⟨probe (2^(2*n)) z (2*n/z+1) 0, h⟩

/-- Extend a bracket to every integer at or above its upper endpoint. -/
private lemma extend {a u v z : ℕ} (hv : u ≤ v)
    (hz : 0 < z) (h : a+u ≤ u^z) : a+v ≤ v^z := by
  induction v, hv using Nat.le_induction with
  | base => exact h
  | succ v huv ih =>
    have hh : v^z < (v+1)^z := Nat.pow_lt_pow_left (Nat.lt_succ_self v) hz.ne'
    omega

theorem exclude {q x z p : ℕ} (hp : 0 < p) (hpq : p < q) (hx : Even x)
    (hsmall : x ≤ 270) (hz : 5 ≤ z) (hzx : 2*z ≤ x)
    (he : 2^x + p = q^z) : False := by
  obtain ⟨n, hn⟩ := hx
  rw [show x = 2*n by omega] at he
  obtain ⟨r, hl, hr⟩ := bracket (n := n) (by omega) hz (by omega)
  have hq : r+1 ≤ q := by
    by_contra! hq
    have h := Nat.pow_le_pow_left (show q ≤ r by omega) z
    omega
  have h := extend hq (by omega) hr
  omega

end ScottStyer.FiniteGap
