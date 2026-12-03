module

public import CyclotomicE4.BresinskyProof.E4.Classification.SinglePurePairCross
public import CyclotomicE4.BresinskyProof.E4.Classification.PurePairSymmetry
public import CyclotomicE4.BresinskyProof.E4.Classification.NormBlockCI
public import CyclotomicE4.BresinskyProof.E4.Classification.ThreeBlockArithmetic
public import CyclotomicE4.BresinskyProof.E4.Classification.SingleGluing

/-!
# A mutual intrinsic pure critical pair forces a complete intersection

The three-plus-one case is assembled from actual normalized-block
arithmetic, symmetry forcing actual block membership, and genuine
single-generator gluing. The remaining crossing case supplies a second
mutual pair. No auxiliary classifying proposition is an input.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

/-- The three-plus-one branch when the third critical row uses the first
parameter positively. Every normalized-block and gluing input is derived. -/
theorem single_block_row_positive_zero_completeIntersection (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w : Fin 4 → ℕ) (hs₂ : w 2 = 0) (hs₃ : w 3 = 0)
    (hw : weight n w = criticalExponent n 2 * n 2) (hp₀ : 0 < w 0) :
    HasCompleteIntersectionPresentation (K := K) n := by
  let q := NormBlockCI.blockGcd n
  let m := NormBlockCI.normalizedThreeBlock n
  have hq : 0 < q := NormBlockCI.blockGcd_pos n hn
  have hm : ∀ i, 0 < m i := NormBlockCI.normalizedThreeBlock_pos n hn
  have hrescale : ∀ i : Fin 3, q * m i = n i.castSucc := by
    intro i
    simpa only [q, m, Nat.mul_comm] using NormBlockCI.normalizedThreeBlock_rescale n i
  have hscaled : PurePairSymmetry.scaledGenerators m q (n 3) = n := by
    funext i
    fin_cases i
    · exact hrescale 0
    · exact hrescale 1
    · exact hrescale 2
    · rfl
  have hcS : CofiniteGenerated (PurePairSymmetry.scaledGenerators m q (n 3)) := by
    rw [hscaled]
    exact hc
  have hminS : MinimalGenerators (PurePairSymmetry.scaledGenerators m q (n 3)) := by
    rw [hscaled]
    exact hminimal
  have hsymS : StandardSymmetric (PurePairSymmetry.scaledGenerators m q (n 3)) hcS := by
    simpa only [hscaled] using hsym
  have hcover1 : PurePairSymmetry.Covered n 1 := by
    refine ⟨Pi.single 0 (criticalExponent n 0), by simp, ?_, ?_⟩
    · exact (weight_single n 0 _).trans hpair
    · simpa only [Pi.single_eq_same] using criticalExponent_pos n hn 0
  have hcover2 : PurePairSymmetry.Covered n 2 := ⟨w, hs₂, hw, hp₀⟩
  have hrow : criticalExponent n 2 * n 2 = w 0 * n 0 + w 1 * n 1 := by
    rw [split_weight_four, hs₂, hs₃] at hw
    simpa only [zero_mul, add_zero] using hw.symm
  have hsize : m 0 = criticalExponent n 1 * criticalExponent n 2 :=
    (normalized_pair_parameters n hn hpair (w 0) (w 1) hrow).1
  have hcop : Nat.Coprime q (n 3) := third_block_gcd_coprime_of_cofinite n hc
  have hmember : Generated m (n 3) :=
    PurePairSymmetry.scaled_symmetric_forces_block_membership m q (n 3)
      hm hq (hn 3) hcop hcS hminS hsymS
      (by simpa only [hscaled] using hcover1)
      (by simpa only [hscaled] using hcover2)
      (by simpa only [hscaled] using hsize)
  obtain ⟨b, hb⟩ := hmember
  have hbaseCI : HasCompleteIntersectionPresentation (K := K) m :=
    NormBlockCI.normalized_three_block_completeIntersection K n hn hpair
  have hglue := SingleGluing.completeIntersection K m b q (n 3) hq (hn 3) hcop hb hbaseCI
  have hback := hasCompleteIntersectionPresentation_reindex splitRotation
    (SingleGluing.generators m q (n 3)) hglue
  have hgenerators : (fun i => SingleGluing.generators m q (n 3) (splitRotation i)) = n := by
    funext i
    fin_cases i
    · exact hrescale 0
    · exact hrescale 1
    · exact hrescale 2
    · rfl
  rw [hgenerators] at hback
  exact hback

/-- Swap only the two members of the first pair. -/
noncomputable def mutualFirstSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1

@[simp] theorem mutualFirstSwap_zero : mutualFirstSwap 0 = 1 := by decide
@[simp] theorem mutualFirstSwap_one : mutualFirstSwap 1 = 0 := by decide
@[simp] theorem mutualFirstSwap_two : mutualFirstSwap 2 = 2 := by decide
@[simp] theorem mutualFirstSwap_three : mutualFirstSwap 3 = 3 := by decide

/-- An actual critical third row supported in the first pair yields
a genuine CI, whichever first-pair coefficient is positive. -/
theorem single_block_critical_row_completeIntersection (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w : Fin 4 → ℕ) (hs₂ : w 2 = 0) (hs₃ : w 3 = 0)
    (hw : weight n w = criticalExponent n 2 * n 2) :
    HasCompleteIntersectionPresentation (K := K) n := by
  by_cases hp₀ : 0 < w 0
  · exact single_block_row_positive_zero_completeIntersection K n hc hn hminimal hsym
      hpair w hs₂ hs₃ hw hp₀
  have hw0 : w 0 = 0 := by omega
  have hp₁ : 0 < w 1 := by
    have hpositive := Nat.mul_pos (criticalExponent_pos n hn 2) (hn 2)
    rw [split_weight_four, hw0, hs₂, hs₃] at hw
    by_contra h
    have hw1 : w 1 = 0 := by omega
    simp only [hw1, zero_mul, zero_add] at hw
    omega
  let e := mutualFirstSwap
  let m := fun i => n (e i)
  let v := fun i => w (e i)
  have hpairm : criticalExponent m 0 * m 0 = criticalExponent m 1 * m 1 := by
    simpa only [m, e, criticalExponent_reindex, mutualFirstSwap_zero,
      mutualFirstSwap_one] using hpair.symm
  have hv : weight m v = criticalExponent m 2 * m 2 := by
    rw [E4.weight_reindex, criticalExponent_reindex]
    simpa [m, v, e] using hw
  have hci := single_block_row_positive_zero_completeIntersection K m
    (E4.cofinite_reindex e n hc) (fun i => hn (e i))
    (minimalGenerators_reindex e n hminimal) (standardSymmetric_reindex e n hc hsym)
    hpairm v (by simpa [v, e] using hs₂) (by simpa [v, e] using hs₃) hv
    (by simpa [v, e] using hp₁)
  have hback := hasCompleteIntersectionPresentation_reindex e.symm m hci
  simpa only [m, Equiv.apply_symm_apply] using hback

/-- The same actual block-row conclusion for the fourth row, by an
explicit transposition of the two remaining generators. -/
theorem single_block_last_row_completeIntersection (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w : Fin 4 → ℕ) (hs₂ : w 2 = 0) (hs₃ : w 3 = 0)
    (hw : weight n w = criticalExponent n 3 * n 3) :
    HasCompleteIntersectionPresentation (K := K) n := by
  let e := SinglePurePairCross.lastSwap
  let m := fun i => n (e i)
  let v := fun i => w (e i)
  have hpairm : criticalExponent m 0 * m 0 = criticalExponent m 1 * m 1 := by
    simpa only [m, e, criticalExponent_reindex, SinglePurePairCross.lastSwap_zero,
      SinglePurePairCross.lastSwap_one] using hpair
  have hv : weight m v = criticalExponent m 2 * m 2 := by
    rw [E4.weight_reindex, criticalExponent_reindex]
    simpa [m, v, e] using hw
  have hci := single_block_critical_row_completeIntersection K m
    (E4.cofinite_reindex e n hc) (fun i => hn (e i))
    (minimalGenerators_reindex e n hminimal) (standardSymmetric_reindex e n hc hsym)
    hpairm v (by simpa [v, e] using hs₃) (by simpa [v, e] using hs₂) hv
  have hback := hasCompleteIntersectionPresentation_reindex e.symm m hci
  simpa only [m, Equiv.apply_symm_apply] using hback

/-- Complete intrinsic mutual-pair case: actual symmetry and a single
mutual pure critical pair force a regular three-equation presentation
of the entire toric kernel. Every selected critical-witness alternative
is covered by a derived block-row or crossing argument. -/
theorem mutual_pure_pair_completeIntersection (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1) :
    HasCompleteIntersectionPresentation (K := K) n := by
  let w₂ := criticalWitness n hn (2 : Fin 4)
  let w₃ := criticalWitness n hn (3 : Fin 4)
  have hs₂ : w₂ 2 = 0 := criticalWitness_self n hn 2
  have hs₃ : w₃ 3 = 0 := criticalWitness_self n hn 3
  have hw₂ : weight n w₂ = criticalExponent n 2 * n 2 := criticalWitness_weight n hn 2
  have hw₃ : weight n w₃ = criticalExponent n 3 * n 3 := criticalWitness_weight n hn 3
  by_cases hp₂ : 0 < w₂ 3
  · by_cases hp₃ : 0 < w₃ 2
    · exact SinglePurePairCross.single_pure_pair_cross_completeIntersection K n hc hn
        hminimal hsym hpair w₂ w₃ hs₂ hs₃ hw₂ hw₃ hp₂ hp₃
    · exact single_block_last_row_completeIntersection K n hc hn hminimal hsym hpair
        w₃ (by omega) hs₃ hw₃
  · exact single_block_critical_row_completeIntersection K n hc hn hminimal hsym hpair
      w₂ hs₂ (by omega) hw₂

end E4.Classification
