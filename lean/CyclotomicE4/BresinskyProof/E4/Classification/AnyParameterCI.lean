module

public import CyclotomicE4.BresinskyProof.E4.Classification.CommonParameterCI
public import CyclotomicE4.BresinskyProof.E4.Classification.ExponentSplits

/-!
# An arbitrary common parameter forces a genuine complete intersection

The change of parameter is an explicit variable permutation, preserving
actual semigroup generation, intrinsic critical coefficients, symmetry,
and the whole-kernel regular-presentation definition of complete intersection.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched
open scoped Classical

/-- Common-parameter witnesses transport by a genuine generator permutation. -/
theorem criticalParameterCover_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (p : Fin 4) (hcover : CriticalParameterCover n p) :
    CriticalParameterCover (fun i => n (e i)) (e.symm p) := by
  intro i hip
  have heip : e i ≠ p := by
    intro h
    apply hip
    exact (e.symm_apply_apply i).symm.trans (congrArg e.symm h)
  obtain ⟨w, hself, hw, hp⟩ := hcover (e i) heip
  refine ⟨fun j => w (e j), hself, ?_, by simpa using hp⟩
  rw [E4.weight_reindex, criticalExponent_reindex]
  simpa using hw

/-- Every actual common-parameter case is an actual complete intersection,
irrespective of which of the four generators is the parameter. -/
theorem parameter_completeIntersection (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (p : Fin 4) (hcover : CriticalParameterCover n p) :
    HasCompleteIntersectionPresentation (K := K) n := by
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 p
  let n' := fun i => n (e i)
  have hc' : CofiniteGenerated n' := E4.cofinite_reindex e n hc
  have hn' : ∀ i, 0 < n' i := fun i => hn (e i)
  have hgap' : ∃ g, ¬ Generated n' g := by
    refine ⟨1, ?_⟩
    intro h
    exact one_not_generated_of_minimal n hn hminimal
      ((E4.generated_reindex e n 1).mp h)
  have hsym' : StandardSymmetric n' hc' := standardSymmetric_reindex e n hc hsym
  have hcover' : CriticalParameterCover n' 0 := by
    have h := criticalParameterCover_reindex e n p hcover
    simpa only [e, Equiv.symm_swap, Equiv.swap_apply_right] using h
  have hci' := CommonParameterCI.common_parameter_completeIntersection K n' hc'
    hgap' hn' hsym' hcover'
  have hci := hasCompleteIntersectionPresentation_reindex e.symm n' hci'
  simpa only [n', Equiv.apply_symm_apply] using hci

/-- In a symmetric non-CI semigroup, each coordinate must be absent from
at least one other selected genuine critical witness. This is a consequence
of the actual CI theorem, not a chosen support-pattern assumption. -/
theorem noCommonVariable_of_nonCI (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hnotCI : ¬ HasCompleteIntersectionPresentation (K := K) n)
    (w : Fin 4 → Fin 4 → ℕ) (hwself : ∀ i, w i i = 0)
    (hw : ∀ i, weight n (w i) = criticalExponent n i * n i) :
    ∀ p, ∃ i, i ≠ p ∧ w i p = 0 := by
  intro p
  by_contra h
  have hwp : ∀ i, i ≠ p → 0 < w i p := by
    intro i hip
    by_contra hz
    apply h
    exact ⟨i, hip, by omega⟩
  apply hnotCI
  apply parameter_completeIntersection K n hc hn hminimal hsym p
  exact ParameterKernel.cover_of_witnesses n p w
    (fun i _ => hwself i) (fun i _ => hw i) hwp

/-- The same restriction for the library's actual selected intrinsic
critical witnesses. -/
theorem intrinsic_criticalWitness_has_zero_of_nonCI (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hnotCI : ¬ HasCompleteIntersectionPresentation (K := K) n) :
    ∀ p, ∃ i, i ≠ p ∧ criticalWitness n hn i p = 0 :=
  noCommonVariable_of_nonCI K n hc hn hminimal hsym hnotCI
    (criticalWitness n hn) (criticalWitness_self n hn) (criticalWitness_weight n hn)

end E4.Classification
