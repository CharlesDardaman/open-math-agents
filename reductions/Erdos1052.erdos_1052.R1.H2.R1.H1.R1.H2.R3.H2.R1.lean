import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2
-- Splits the dyadic-mass bound into the three cases z = 5, z = 7 and z arbitrary (z != 5, z != 7).
-- Each case carries its own z-specific exclusion set, so the three are genuinely different sub-problems.
-- Credit: @CharlesDardaman

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1

open Finset

def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    (5 % 3 = 2 → Odd (n.factorization 5) → n.factorization 5 % 6 = 1) →
    ((n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d)) →
    ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), (p + 1).factorization 2 ≤ C

def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 7) →
    (7 % 3 = 2 → Odd (n.factorization 7) → n.factorization 7 % 6 = 1) →
    (41 ≤ n.factorization 7 ∧
      (∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d)) →
    ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({7} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), (p + 1).factorization 2 ≤ C

def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ,
    z.Prime → 5 ≤ z → z < 2100 → z ≠ 5 → z ≠ 7 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2), (p + 1).factorization 2 ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨C1, hC1⟩ ⟨C2, hC2⟩ ⟨C3, hC3⟩
  refine ⟨max (max C1 C2) C3, ?_⟩
  intro n hnz z hz hlo hhi hrep hmod h5 h7
  rcases eq_or_ne z 5 with rfl | hne5
  · have h5v : (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
        (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
          n.factorization 5 % (2 * d) ≠ d) := h5 (by decide)
    have h := hC1 n hnz hrep hmod h5v
    exact h.trans (by omega : C1 ≤ max (max C1 C2) C3)
  · rcases eq_or_ne z 7 with rfl | hne7
    · have h7v : 41 ≤ n.factorization 7 ∧
          (∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
            n.factorization 7 % (2 * d) ≠ d) := h7 (by decide)
      have h := hC2 n hnz hrep hmod h7v
      exact h.trans (by omega : C2 ≤ max (max C1 C2) C3)
    · have h := hC3 n hnz z hz hlo hhi hne5 hne7 hrep hmod
      exact h.trans (by omega : C3 ≤ max (max C1 C2) C3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R1
