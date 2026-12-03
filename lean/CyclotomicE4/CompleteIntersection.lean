import CyclotomicE4.Definitions
import CyclotomicE4.BresinskyProof.E4.Classification.BinomialKernel

namespace CyclotomicE4.NumericalSemigroup

open MvPolynomial
open NightResearch.MarkovConnectivity
open E4.Classification.BinomialKernel

private theorem definingIdeal_eq_monomial_kernel (M : NumericalSemigroup)
    (K : Type*) [Field K] :
    M.definingIdeal K = RingHom.ker (AddMonoidAlgebra.mapDomainRingHom K
      (Finsupp.weight fun i : M.MinimalGenerator => i.val.val)) := by
  let w : (M.MinimalGenerator →₀ ℕ) →+ ℕ := Finsupp.weight fun i => i.val.val
  let f := AddMonoidAlgebra.mapDomainRingHom K w
  have hmap : (M.presentationMap K).toRingHom =
      (Polynomial.toFinsuppIso K).symm.toRingHom.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change M.presentationMap K (MvPolynomial.C c) = _
      rw [presentationMap, MvPolynomial.aeval_C]
      apply (Polynomial.toFinsuppIso K).injective
      change (Polynomial.C c).toFinsupp =
        AddMonoidAlgebra.mapDomain w (AddMonoidAlgebra.single 0 c)
      rw [Polynomial.toFinsupp_C, AddMonoidAlgebra.mapDomain_single, map_zero]
    · intro i
      change M.presentationMap K (MvPolynomial.X i) = _
      rw [presentationMap, MvPolynomial.aeval_X]
      apply (Polynomial.toFinsuppIso K).injective
      change ((Polynomial.X : Polynomial K) ^ i.val.val).toFinsupp =
        AddMonoidAlgebra.mapDomain w (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
      rw [Polynomial.toFinsupp_X_pow, AddMonoidAlgebra.mapDomain_single]
      simp [w, Finsupp.weight_single]
  rw [definingIdeal, hmap]
  ext p
  simp [f, w, RingHom.mem_ker]

/-- The same normalized binomial generators work over any coefficient field.
Connectivity by the translated moves depends only on the exponent vectors. -/
theorem IsCompleteIntersection.changeField {M : NumericalSemigroup}
    {K L : Type*} [Field K] [Field L] (h : M.IsCompleteIntersection K) :
    M.IsCompleteIntersection L := by
  classical
  obtain ⟨relations, hbin, hspan⟩ := h
  choose left right hdistinct hrelation using hbin
  let endpoints (i : Fin (M.embeddingDimension - 1)) (side : Bool) :=
    if side then right i else left i
  let w : (M.MinimalGenerator →₀ ℕ) →+ ℕ := Finsupp.weight fun i => i.val.val
  have hrelations : relations = endpointBinomial K endpoints := by
    funext i
    exact hrelation i
  have hkernel : RingHom.ker (AddMonoidAlgebra.mapDomainRingHom K w) =
      endpointIdeal K endpoints := by
    rw [← M.definingIdeal_eq_monomial_kernel K, hspan, hrelations, endpointIdeal]
  have hhomogeneous (i : Fin (M.embeddingDimension - 1)) :
      w (endpoints i false) = w (endpoints i true) := by
    have hmem : endpointBinomial K endpoints i ∈
        RingHom.ker (AddMonoidAlgebra.mapDomainRingHom K w) := by
      rw [hkernel]
      exact Ideal.subset_span ⟨i, rfl⟩
    have hzero := RingHom.mem_ker.mp hmem
    simp only [endpointBinomial, map_sub, monomialMap_single, sub_eq_zero] at hzero
    exact Finsupp.single_left_injective (one_ne_zero : (1 : K) ≠ 0) hzero
  have hconnected :=
    (monomial_kernel_eq_endpointIdeal_iff_connected K endpoints w hhomogeneous).mp hkernel
  refine ⟨endpointBinomial L endpoints, fun i => ⟨left i, right i, hdistinct i, rfl⟩, ?_⟩
  rw [M.definingIdeal_eq_monomial_kernel L]
  exact (monomial_kernel_eq_endpointIdeal_iff_connected L endpoints w hhomogeneous).mpr hconnected

/-- Being a complete intersection is independent of the choice of field. -/
theorem isCompleteIntersection_iff_of_fields (M : NumericalSemigroup)
    (K L : Type*) [Field K] [Field L] : M.IsCompleteIntersection K ↔ M.IsCompleteIntersection L :=
  ⟨IsCompleteIntersection.changeField, IsCompleteIntersection.changeField⟩

end CyclotomicE4.NumericalSemigroup
