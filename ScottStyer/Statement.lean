import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Basic

/-!
# The prime-base statement

Bases are ordered only on the left, and all three exponents are positive.
The lists below are part of the statement. Multiple solutions are expressed
by distinct triples, with no premise of finiteness.
-/

namespace ScottStyer

abbrev Triple := ℕ × ℕ × ℕ

def Sol (a b c : ℕ) (u : Triple) : Prop :=
  0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 ∧ a^u.1 + b^u.2.1 = c^u.2.2

def Multiple (a b c : ℕ) : Prop :=
  ∃ u v : Triple, u ≠ v ∧ Sol a b c u ∧ Sol a b c v

def listed : ℕ → ℕ → ℕ → List Triple
  | 2, 3, 5  => [(1,1,1), (4,2,2)]
  | 2, 3, 11 => [(1,2,1), (3,1,1)]
  | 2, 5, 3  => [(1,2,3), (2,1,2)]
  | 2, 7, 3  => [(1,1,2), (5,2,4)]
  | 3, 5, 2  => [(1,1,3), (1,3,7), (3,1,5)]
  | 3, 13, 2 => [(1,1,4), (5,1,8)]
  | _, _, _ => []

def Six (a b c : ℕ) : Prop :=
  (a = 2 ∧ b = 3 ∧ c = 5) ∨ (a = 2 ∧ b = 3 ∧ c = 11) ∨
  (a = 2 ∧ b = 5 ∧ c = 3) ∨ (a = 2 ∧ b = 7 ∧ c = 3) ∨
  (a = 3 ∧ b = 5 ∧ c = 2) ∨ (a = 3 ∧ b = 13 ∧ c = 2)

structure Bases (a b c : ℕ) : Prop where
  pa : a.Prime
  pb : b.Prime
  pc : c.Prime
  ab : a < b
  ac : a ≠ c
  bc : b ≠ c

/-- Le–Styer (2023), Conjecture 1.7, also Le–Scott–Styer (2024),
Conjecture 1.1. This deliberately does not concern general coprime bases. -/
def PrimeBaseConjecture : Prop :=
  ∀ a b c : ℕ, Bases a b c →
    (Multiple a b c ↔ Six a b c) ∧
    (Six a b c → ∀ u : Triple, Sol a b c u ↔ u ∈ listed a b c)

/-- The statement of the upstream positive-integer Beal theorem.
A reference to its actual proof, with no axiomatic declaration, is supplied
in the entry point. -/
def CommonPrime : Prop :=
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a^x + b^y = c^z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

/-- A convenient direct consequence at coprime bases. -/
theorem oneSmall (hb : CommonPrime) {a b c x y z : ℕ}
    (ha : 0 < a) (hh : 0 < b) (hc : 0 < c) (hcop : a.Coprime b)
    (eq : a^x + b^y = c^z) : x ≤ 2 ∨ y ≤ 2 ∨ z ≤ 2 := by
  by_contra! h
  obtain ⟨p, hp, hpa, hpb, _⟩ := hb a b c x y z ha hh hc h.1 h.2.1 h.2.2 eq
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

end ScottStyer
