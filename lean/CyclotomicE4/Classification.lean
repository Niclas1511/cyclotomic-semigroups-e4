import CyclotomicE4.Numerator
import CyclotomicE4.Symmetry
import CyclotomicE4.Markov
import CyclotomicE4.ClassificationInput
import CyclotomicE4.BinomialCI
import CyclotomicE4.BresinskyProof.E4.Classification.Reduction
import CyclotomicE4.BresinskyProof.E4.Classification.OneSidedPurePair
import CyclotomicE4.BresinskyProof.E4.Classification.GlobalMutualPureClosure

namespace CyclotomicE4

open Polynomial

open NightResearch.MarkovConnectivity in
private theorem bresinskyData_of_torus_kernel (K : Type*) [Field K] {M : NumericalSemigroup}
    {n : Fin 4 → ℕ} (h : NumberedGenerators M n) (a b : Fin 4 → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hk : RingHom.ker (NightResearch.MarkovConnectivity.torusParametrization K n) =
      NightResearch.MarkovConnectivity.bresinskyIdeal K a b) :
    ∃ p : BresinskyData, NumberedGenerators M p.n ∧
      p.resolutionIdeal K = Ideal.span (Set.range (p.resolutionBinomial K)) := by
  let p : BresinskyData :=
    ⟨n, a, b, h.positive, ha, hb, homogeneous_of_torus_kernel_eq K a b n hk⟩
  refine ⟨p, h, ?_⟩
  rw [BresinskyData.resolutionIdeal, ← p.polynomialParametrization_eq_resolutionPresentation K,
    ← torusParametrization_ker]
  exact hk

open E4.Classification in
/-- Bresinsky's reduction from a pure critical relation to a complete
intersection, with all ideals and relations taken over the same field. -/
private theorem no_pure_critical_pair_of_nonCI (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : Cyclotomic.CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hm : Cyclotomic.MinimalGenerators n) (hs : StandardSymmetric n hc)
    (hnotCI : ¬ Cyclotomic.HasCompleteIntersectionPresentation (K := K) n) :
    NoPureCriticalPair n := by
  classical
  by_contra hpure
  unfold NoPureCriticalPair at hpure
  push Not at hpure
  obtain ⟨i, j, hij, k, hrel⟩ := hpure
  obtain ⟨a, b, hab, hmutual⟩ :=
    OneSidedPurePair.one_sided_implies_mutual_of_symmetric_nonCI K n hc hn hm hs hnotCI hij k hrel
  obtain ⟨e, he0, he1⟩ := OneSidedPurePair.permutation_first_two a b hab
  let m := fun i => n (e i)
  have hpair : criticalExponent m 0 * m 0 = criticalExponent m 1 * m 1 := by
    simpa only [m, criticalExponent_reindex, he0, he1] using hmutual
  have hci := mutual_pure_pair_completeIntersection K m (E4.cofinite_reindex e n hc)
    (fun i => hn (e i)) (minimalGenerators_reindex e n hm)
    (standardSymmetric_reindex e n hc hs) hpair
  have hback := hasCompleteIntersectionPresentation_reindex e.symm m hci
  exact hnotCI (by simpa only [m, Equiv.apply_symm_apply] using hback)

/-- Bresinsky's five-binomial presentation (1975, §3, Theorem 3), in the
order of the generators used in Section 2.1 of the manuscript. The imported
structural proofs are adapted from the archived Lean formalization. -/
theorem bresinsky_classification (K : Type*) [Field K] (M : NumericalSemigroup)
    (hreflect : ∀ m < conductor M,
      m ∈ M.toAddSubmonoid ↔ conductor M - 1 - m ∉ M.toAddSubmonoid)
    (hemb : M.embeddingDimension = 4)
    (hnci : ¬ M.IsCompleteIntersection K) :
    ∃ p : BresinskyData, NumberedGenerators M p.n ∧
      p.resolutionIdeal K = Ideal.span (Set.range (p.resolutionBinomial K)) := by
  obtain ⟨n, hnum⟩ := exists_numberedGenerators hemb
  have hsym := hnum.archiveSymmetric hreflect
  have hnotCI : ¬ Cyclotomic.HasCompleteIntersectionPresentation (K := K) n := by
    intro hci
    exact hnci (NumberedGenerators.isCompleteIntersection_of_archive K hnum hnum.positive hci)
  have hno := no_pure_critical_pair_of_nonCI K n hnum.archiveCofinite
    hnum.positive hnum.archiveMinimal hsym hnotCI
  obtain ⟨e, a, b, ha, hb, hk⟩ :=
    E4.Classification.bresinsky_kernel_of_noPureCriticalPair K n hnum.archiveCofinite
      hnum.positive hnum.archiveMinimal hsym hnotCI hno
  exact bresinskyData_of_torus_kernel K (hnum.reindex e) a b ha hb hk

/-- The factorization used in Section 2.5. The geometric factor removes
the first generator's copy of Φ₁, and the remaining three signs give −Q. -/
theorem neg_hilbertNumerator_cyclotomic_product (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hc : M.IsCyclotomic) :
    ∃ indices : List ℕ, (∀ j ∈ indices, 0 < j) ∧
      -hilbertNumerator M n = (indices.map (fun j => cyclotomic j ℂ)).prod := by
  obtain ⟨indices, hindices, hfactor⟩ := hc
  have hmap : M.semigroupPolynomial.map (Int.castRingHom ℂ) =
      (indices.map (fun j => cyclotomic j ℂ)).prod := by
    rw [hfactor, Polynomial.map_list_prod, List.map_map]
    simp only [Function.comp_def, map_cyclotomic_int]
  have hgeom : (∏ j ∈ (n 0).divisors.erase 1, cyclotomic j ℂ) = geometric (n 0) :=
    prod_cyclotomic_eq_geom_sum (hn 0) ℂ
  have hd (i : Fin 4) :
      (∏ j ∈ (n i).divisors, cyclotomic j ℂ) = -(1 - (X : Polynomial ℂ) ^ n i) := by
    rw [prod_cyclotomic_eq_X_pow_sub_one (hn i) ℂ, neg_sub]
  refine ⟨indices ++ ((n 0).divisors.erase 1).toList ++ (n 1).divisors.toList ++
    (n 2).divisors.toList ++ (n 3).divisors.toList, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_append, Finset.mem_toList] at hj
    rcases hj with ((((h | h) | h) | h) | h)
    · exact hindices j h
    · exact Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase h)
    all_goals exact Nat.pos_of_mem_divisors h
  · simp only [List.map_append, List.prod_append, Finset.prod_map_toList, hgeom]
    simp only [hilbertNumerator, Fin.prod_univ_three, hmap]
    rw [hd 1, hd 2, hd 3]
    simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
      show (2 : Fin 3).succ = 3 from rfl]
    ring

/-- Each root of the Hilbert numerator is a root of unity. -/
theorem hilbertNumerator_roots_of_unity (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hc : M.IsCyclotomic) (z : ℂ)
    (hz : (hilbertNumerator M n).IsRoot z) : ∃ j : ℕ, 0 < j ∧ z ^ j = 1 := by
  obtain ⟨indices, hindices, hfactor⟩ := neg_hilbertNumerator_cyclotomic_product M n hn hc
  have hzero : (-hilbertNumerator M n).eval z = 0 := by
    rw [eval_neg, hz, neg_zero]
  rw [hfactor, eval_list_prod, List.map_map, List.prod_eq_zero_iff] at hzero
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hzero
  have hr : (cyclotomic j ℂ).IsRoot z := he
  have hpow := hr.dvd (cyclotomic.dvd_X_pow_sub_one j ℂ)
  exact ⟨j, hindices j hj, by
    simpa only [IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] using hpow⟩

/-- The roots of unity used in the moment argument have norm one. -/
theorem hilbertNumerator_roots_unit (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hc : M.IsCyclotomic) (z : ℂ)
    (hz : (hilbertNumerator M n).IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨j, hj, hpow⟩ := hilbertNumerator_roots_of_unity M n hn hc z hz
  have hnrm : ‖z‖ ^ j = 1 := by rw [← norm_pow, hpow, norm_one]
  exact (pow_left_inj₀ (norm_nonneg z) zero_le_one hj.ne').mp (hnrm.trans (one_pow j).symm)

end CyclotomicE4
