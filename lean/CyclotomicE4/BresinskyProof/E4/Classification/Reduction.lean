module

public import CyclotomicE4.BresinskyProof.E4.Classification.SubcriticalWitnesses
public import CyclotomicE4.BresinskyProof.E4.Classification.FiveKernel
public import CyclotomicE4.BresinskyProof.E4.Classification.Transport

/-! The branch of Bresinsky’s classification without a pure critical pair. -/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

/-- The full actual-kernel classification in the branch with no pure
critical pair. No support, exponent bound, split, or kernel is an input. -/
theorem bresinsky_kernel_of_noPureCriticalPair (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hnotCI : ¬ HasCompleteIntersectionPresentation (K := K) n)
    (hno : NoPureCriticalPair n) :
    ∃ (e : Equiv.Perm (Fin 4)) (a b : Fin 4 → ℕ),
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      RingHom.ker (NightResearch.MarkovConnectivity.torusParametrization K
        (fun i => n (e i))) =
      NightResearch.MarkovConnectivity.bresinskyIdeal K a b := by
  let w := criticalWitness n hn
  have hself : ∀ i, w i i = 0 := criticalWitness_self n hn
  have hw : ∀ i, weight n (w i) = criticalExponent n i * n i :=
    criticalWitness_weight n hn
  have htwo : ∀ i, 2 ≤ (Finset.univ.filter (fun j => 0 < w i j)).card :=
    fun i => critical_witness_two_positive_of_noPure n hn hno i (w i) (hself i) (hw i)
  have hbound : ∀ i j, w i j < criticalExponent n j :=
    fun i => critical_witness_subcritical_of_symmetric_nonCI K n hc hn hminimal hsym
      hnotCI hno i (w i) (hself i) (hw i)
  obtain ⟨e, a, b, ha, hb, hrows, hab, hbb⟩ :=
    SupportReduction.support_reduction_bresinsky K n hc hn hminimal hsym
      hnotCI w hself hw htwo hbound
  refine ⟨e, a, b, ha, hb, ?_⟩
  exact FiveKernel.intrinsic_bresinsky_whole_kernel K (fun i => n (e i)) a b
    (E4.cofinite_reindex e n hc) (fun i => hn (e i))
    (minimalGenerators_reindex e n hminimal) ha hb
    (standardSymmetric_reindex e n hc hsym) hrows hab hbb

end E4.Classification
