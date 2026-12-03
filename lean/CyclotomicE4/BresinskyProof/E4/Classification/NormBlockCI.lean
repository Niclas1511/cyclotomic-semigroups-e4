module

public import CyclotomicE4.BresinskyProof.E4.Classification.ThreeGeneratorPureCI

/-!
# The normalized three-generator block is an actual complete intersection

A pure intrinsic critical relation of the original four-generator
semigroup supplies explicit two-plus-one gluing data after dividing the
first three generators by their common gcd. No symmetry, cofiniteness,
minimality, or proposed kernel is needed for this conclusion.
-/

@[expose] public section
namespace E4.Classification.NormBlockCI

open Cyclotomic

/-- The actual gcd of the first three generator values. -/
def blockGcd (n : Fin 4 → ℕ) : ℕ := Nat.gcd (Nat.gcd (n 0) (n 1)) (n 2)

/-- The actual normalized three-generator block. -/
def normalizedThreeBlock (n : Fin 4 → ℕ) : Fin 3 → ℕ :=
  ![n 0 / blockGcd n, n 1 / blockGcd n, n 2 / blockGcd n]

theorem blockGcd_pos (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) : 0 < blockGcd n :=
  Nat.gcd_pos_of_pos_left (n 2) (Nat.gcd_pos_of_pos_left (n 1) (hn 0))

theorem blockGcd_dvd (n : Fin 4 → ℕ) (i : Fin 3) : blockGcd n ∣ n i.castSucc := by
  fin_cases i
  · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

theorem normalizedThreeBlock_pos (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) :
    ∀ i, 0 < normalizedThreeBlock n i := by
  intro i
  have hdvd := blockGcd_dvd n i
  have hp := Nat.div_pos (Nat.le_of_dvd (hn i.castSucc) hdvd) (blockGcd_pos n hn)
  fin_cases i <;> simpa [normalizedThreeBlock] using hp

theorem normalizedThreeBlock_rescale (n : Fin 4 → ℕ) (i : Fin 3) :
    normalizedThreeBlock n i * blockGcd n = n i.castSucc := by
  have h := Nat.div_mul_cancel (blockGcd_dvd n i)
  fin_cases i <;> simpa [normalizedThreeBlock] using h

/-- Explicit genuine gluing data for the normalized block, derived even
from a one-sided critical relation in the original four-generator monoid. -/
theorem normalized_block_gluing_data (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (k : ℕ) (hrel : criticalExponent n 0 * n 0 = k * n 1) :
    ∃ D : ThreeGeneratorPureCI.GluingData,
      ThreeGeneratorPureCI.generators D = normalizedThreeBlock n := by
  let g := Nat.gcd (n 0) (n 1)
  let q := blockGcd n
  let G := g / q
  let H := n 2 / q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (n 1) (hn 0)
  have hq : 0 < q := blockGcd_pos n hn
  have hqg : q ∣ g := Nat.gcd_dvd_left _ _
  have hqn : q ∣ n 2 := Nat.gcd_dvd_right _ _
  have hG : 0 < G := Nat.div_pos (Nat.le_of_dvd hg hqg) hq
  have hH : 0 < H := Nat.div_pos (Nat.le_of_dvd (hn 2) hqn) hq
  have hGq : G * q = g := Nat.div_mul_cancel hqg
  have hHq : H * q = n 2 := Nat.div_mul_cancel hqn
  have hcross : g * H = G * n 2 := by nlinarith only [hGq, hHq]
  have hnorm := critical_pure_relation_normalization n hn
    (show (0 : Fin 4) ≠ 1 by decide) k hrel
  have hn0 : n 0 = k * g := hnorm.1
  have hn1 : n 1 = criticalExponent n 0 * g := hnorm.2
  have hk : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hn0
    have hp := hn 0
    omega
  have hmem : Generated ![k, criticalExponent n 0] H := by
    apply (pure_critical_pair_gcd_membership n hn (show (0 : Fin 4) ≠ 1 by decide) k hrel H).mp
    change Generated n (g * H)
    rw [hcross]
    exact generated_mul_generator n 2 G
  obtain ⟨s, t, hst⟩ := (generated_pair_iff k (criticalExponent n 0) H).mp hmem
  let D : ThreeGeneratorPureCI.GluingData :=
    ⟨k, criticalExponent n 0, G, H, s, t, hk, criticalExponent_pos n hn 0,
      hG, hH, (critical_pure_relation_coprime n hn
        (show (0 : Fin 4) ≠ 1 by decide) k hrel).symm,
      Nat.coprime_div_gcd_div_gcd hq, hst⟩
  refine ⟨D, ?_⟩
  funext i
  fin_cases i
  · change G * k = n 0 / q
    rw [hn0, Nat.mul_div_assoc _ hqg]
    exact Nat.mul_comm _ _
  · change G * criticalExponent n 0 = n 1 / q
    rw [hn1, Nat.mul_div_assoc _ hqg]
    exact Nat.mul_comm _ _
  · rfl

/-- Genuine CI of the actual normalized three-generator block. This
statement already covers one-sided pure criticality, without assuming
that the target exponent is itself intrinsic. -/
theorem normalized_three_block_completeIntersection_of_pure (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (k : ℕ)
    (hrel : criticalExponent n 0 * n 0 = k * n 1) :
    HasCompleteIntersectionPresentation (K := K) (normalizedThreeBlock n) := by
  obtain ⟨D, hD⟩ := normalized_block_gluing_data n hn k hrel
  rw [← hD]
  exact ThreeGeneratorPureCI.gluing_completeIntersection K D

/-- The mutual-pair form used in the remaining global pure-pair branch. -/
theorem normalized_three_block_completeIntersection (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1) :
    HasCompleteIntersectionPresentation (K := K) (normalizedThreeBlock n) :=
  normalized_three_block_completeIntersection_of_pure K n hn (criticalExponent n 1) hpair

end E4.Classification.NormBlockCI
