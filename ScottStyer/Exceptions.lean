import ScottStyer.Statement
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The six exceptional bases

These checks do not invoke the published classifications of the six triples.
By the common-prime theorem an exponent must be at most two. For x or y
fixed at one or two, compare two periodic tails modulo a computed integer.
This leaves all three exponents in the box [1,30]³.
-/

namespace ScottStyer.Exceptions

/-- Any residue after the ninth is in the indicated finite block. -/
private theorem periodic {a k m n : ℕ} (hk : 0 < k) (hp : a^(9+k) ≡ a^9 [MOD m])
    (hn : 9 ≤ n) : ∃ i < k, a^n ≡ a^(9+i) [MOD m] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 9+k
    · exact ⟨n-9, by omega, by rw [Nat.add_sub_of_le hn]⟩
    obtain ⟨i, hi, he⟩ := ih (n-k) (by omega) (by omega)
    refine ⟨i, hi, Nat.ModEq.trans ?_ he⟩
    have hm := hp.mul_right (a^(n-(9+k)))
    rw [← pow_add, ← pow_add, show 9+k+(n-(9+k)) = n by omega,
      show 9+(n-(9+k)) = n-k by omega] at hm
    exact hm

/-- For period 256 on the first base the second only needs period 16. -/
private def periodB (k : ℕ) := if k = 256 then 16 else k

/-- The gcd proposes a modulus. Both periods and disjointness are checked. -/
private def tail (a b f k : ℕ) : Bool :=
  let m := Nat.gcd (a^(9+k) - a^9) (b^(9+periodB k) - b^9)
  decide (0 < k) && decide (a^(9+k) % m = a^9 % m) &&
    decide (0 < periodB k) && decide (b^(9+periodB k) % m = b^9 % m) &&
    (List.range k).all fun i => (List.range (periodB k)).all fun j =>
      decide ((a^(9+i)+f) % m ≠ (b^(9+j)) % m)

private theorem tail_correct {a b f k x z : ℕ} (h : tail a b f k = true)
    (e : a^x + f = b^z) : x ≤ 8 ∨ z ≤ 8 := by
  by_contra! bad
  let m := Nat.gcd (a^(9+k) - a^9) (b^(9+periodB k) - b^9)
  simp only [tail, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hk, ha⟩, hk'⟩, hb⟩, sep⟩ := h
  obtain ⟨i, hi, he⟩ := periodic (a := a) (m := m) hk ha bad.1
  obtain ⟨j, hj, he'⟩ := periodic (a := b) (m := m) hk' hb bad.2
  apply sep i hi j hj
  exact (he.symm.add_right f).trans (by rw [e]; exact he')

/-- Each row supplies one period for each choice of small exponent.
The order is x = 1, x = 2, y = 1, y = 2. -/
private def tails (a b c i j k l : ℕ) : Bool :=
  tail b c a i && tail b c (a^2) j && tail a c b k && tail a c (b^2) l

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6000000 in
private theorem periods :
    tails 2 3 5 6 2 1 16 = true ∧
    tails 2 3 11 5 2 12 4 = true ∧
    tails 2 5 3 54 18 2 4 = true ∧
    tails 2 7 3 18 1 2 16 = true ∧
    tails 3 5 2 64 1 16 2 = true ∧
    tails 3 13 2 40 1 256 2 = true := by decide +kernel

private theorem tails_for {a b c : ℕ} (h : Six a b c) :
    ∃ i j k l, tails a b c i j k l = true := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := periods
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨_,_,_,_,h₁⟩
  · exact ⟨_,_,_,_,h₂⟩
  · exact ⟨_,_,_,_,h₃⟩
  · exact ⟨_,_,_,_,h₄⟩
  · exact ⟨_,_,_,_,h₅⟩
  · exact ⟨_,_,_,_,h₆⟩

private theorem small {a b c x y z : ℕ} (hb : CommonPrime) (h : Six a b c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (eq : a^x + b^y = c^z) :
    z < 31 ∧ x < (if z ≤ 8 then 31 else 9) ∧ y < (if z ≤ 8 then 31 else 9) := by
  have basics : 2 ≤ a ∧ a ≤ 13 ∧ 2 ≤ b ∧ b ≤ 13 ∧ 2 ≤ c ∧ c ≤ 13 ∧ a.Coprime b := by
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  obtain ⟨ha,ha',hd,hd',hc,hc',hcop⟩ := basics
  obtain ⟨i,j,k,l,ht⟩ := tails_for h
  simp only [tails, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨t₁,t₂⟩,t₃⟩,t₄⟩ := ht
  have alt : z ≤ 8 ∨ (x ≤ 8 ∧ y ≤ 8) := by
    rcases oneSmall hb (by omega) (by omega) (by omega) hcop eq with h|h|h
    · rcases (show x = 1 ∨ x = 2 by omega) with rfl|rfl
      · have := tail_correct (x := y) (z := z) t₁ (by simpa [add_comm] using eq)
        omega
      · have := tail_correct (x := y) (z := z) t₂ (by rw [add_comm]; exact eq)
        omega
    · rcases (show y = 1 ∨ y = 2 by omega) with rfl|rfl
      · have := tail_correct (x := x) (z := z) t₃ (by simpa using eq)
        omega
      · have := tail_correct t₄ eq
        omega
    · omega
  have bd {d n : ℕ} (hd : 2 ≤ d) (hle : d ≤ 13) (hn : n ≤ 8) : d^n ≤ 13^8 :=
    (Nat.pow_le_pow_right (by omega : 0 < d) hn).trans (Nat.pow_le_pow_left hle _)
  have upper : c^z < 2^31 := by
    rcases alt with h|h
    · have := bd hc hc' h
      omega
    · have e₁ := bd ha ha' h.1
      have e₂ := bd hd hd' h.2
      omega
  have cut {d n : ℕ} (hd : 2 ≤ d) (hpow : d^n ≤ c^z) : n < 31 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hd n).trans_lt (hpow.trans_lt upper))
  refine ⟨cut hc le_rfl, ?_⟩
  by_cases hsmall : z ≤ 8
  · rw [ite_eq_left hsmall]
    exact ⟨cut ha (by omega), cut hd (by omega)⟩
  · rw [ite_eq_right hsmall]
    omega

private def box (a b c : ℕ) : Bool :=
  (List.range 31).all fun z =>
    (List.range (if z ≤ 8 then 31 else 9)).all fun x =>
    (List.range (if z ≤ 8 then 31 else 9)).all fun y =>
    if 0 < x ∧ 0 < y ∧ 0 < z ∧ a^x + b^y = c^z
    then decide ((x,y,z) ∈ listed a b c)
    else true

set_option maxRecDepth 3000 in
set_option maxHeartbeats 6000000 in
private theorem boxes : box 2 3 5 = true ∧ box 2 3 11 = true ∧ box 2 5 3 = true ∧
    box 2 7 3 = true ∧ box 3 5 2 = true ∧ box 3 13 2 = true := by decide +kernel

private theorem allListed {a b c : ℕ} (hb : CommonPrime) (h : Six a b c)
    {u : Triple} (hu : Sol a b c u) : u ∈ listed a b c := by
  obtain ⟨x,y,z⟩ := u
  change 0 < x ∧ 0 < y ∧ 0 < z ∧ a^x + b^y = c^z at hu
  obtain ⟨hx,hy,hz,eq⟩ := hu
  obtain ⟨bz,bx,by'⟩ := small hb h hx hy hz eq
  have bo : box a b c = true := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := boxes
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
  have hz' := List.all_eq_true.mp bo z (List.mem_range.mpr bz)
  have hx' := List.all_eq_true.mp hz' x (List.mem_range.mpr bx)
  have hy' := List.all_eq_true.mp hx' y (List.mem_range.mpr by')
  simpa only [ite_eq_left (show 0 < x ∧ 0 < y ∧ 0 < z ∧ a^x + b^y = c^z from
    ⟨hx,hy,hz,eq⟩), decide_eq_true_eq] using hy'

theorem correct {a b c : ℕ} (hb : CommonPrime) (h : Six a b c) :
    ∀ u : Triple, Sol a b c u ↔ u ∈ listed a b c := by
  intro u
  refine ⟨allListed hb h, ?_⟩
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp only [listed, List.mem_cons, List.not_mem_nil, or_false]
  · rintro (rfl|rfl) <;> norm_num [Sol]
  · rintro (rfl|rfl) <;> norm_num [Sol]
  · rintro (rfl|rfl) <;> norm_num [Sol]
  · rintro (rfl|rfl) <;> norm_num [Sol]
  · rintro (rfl|rfl|rfl) <;> norm_num [Sol]
  · rintro (rfl|rfl) <;> norm_num [Sol]

theorem multiple {a b c : ℕ} (h : Six a b c) : Multiple a b c := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨(1,1,1),(4,2,2), by norm_num [Sol]⟩
  · exact ⟨(1,2,1),(3,1,1), by norm_num [Sol]⟩
  · exact ⟨(1,2,3),(2,1,2), by norm_num [Sol]⟩
  · exact ⟨(1,1,2),(5,2,4), by norm_num [Sol]⟩
  · exact ⟨(1,1,3),(1,3,7), by norm_num [Sol]⟩
  · exact ⟨(1,1,4),(5,1,8), by norm_num [Sol]⟩

end ScottStyer.Exceptions
