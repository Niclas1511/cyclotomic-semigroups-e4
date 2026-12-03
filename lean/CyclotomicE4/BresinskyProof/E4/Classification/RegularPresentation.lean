module

public import CyclotomicE4.BresinskyProof.Cyclotomic.Algebra

/-!
# Constructive regular-presentation helpers for the principal-class cases

No height/Cohen--Macaulay theorem is assumed.  The final equation is proved
regular by embedding the previous quotient in a domain.  The hypotheses
on that embedding and the earlier equations must still be supplied by
the actual principal-class presentation.
-/

@[expose] public section
namespace E4.Classification

open scoped Pointwise

/-- Weak regularity becomes genuine regularity when the whole list vanishes
under a homomorphism to a nontrivial ring. -/
theorem regular_of_weaklyRegular_in_kernel {R S : Type*}
    [CommRing R] [CommRing S] [Nontrivial S]
    (rs : List R) (hreg : RingTheory.Sequence.IsWeaklyRegular R rs)
    (φ : R →+* S) (hzero : ∀ r ∈ rs, φ r = 0) :
    RingTheory.Sequence.IsRegular R rs := by
  refine ⟨hreg, ?_⟩
  change (⊤ : Ideal R) ≠ Ideal.ofList rs • ⊤
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  intro htop
  have hle : Ideal.ofList rs ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    intro r hr
    exact hzero r hr
  have hone : (1 : R) ∈ RingHom.ker φ :=
    hle (htop ▸ (show (1 : R) ∈ (⊤ : Ideal R) from trivial))
  exact one_ne_zero (by simpa only [RingHom.mem_ker, map_one] using hone)

/-- A domain-valued parametrization detects the last non-zero-divisor
modulo its entire kernel. -/
theorem regular_mod_kernel_of_domain {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (I : Ideal R) (hker : RingHom.ker φ = I)
    (f : R) (hf : φ f ≠ 0) :
    IsSMulRegular (R ⧸ I) f := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  rw [← hker, RingHom.mem_ker] at hx ⊢
  have hmul : φ f * φ x = 0 := by simpa only [smul_eq_mul, map_mul] using hx
  exact (mul_eq_zero.mp hmul).resolve_left hf

/-- Append one actual regular equation to a known weakly regular prefix.
This is a proof criterion, not a replacement definition of CI. -/
theorem weaklyRegular_append_of_domain_kernel {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain S]
    (rs : List R) (hreg : RingTheory.Sequence.IsWeaklyRegular R rs)
    (φ : R →+* S) (hker : RingHom.ker φ = Ideal.ofList rs)
    (f : R) (hf : φ f ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular R (rs ++ [f]) := by
  rw [RingTheory.Sequence.isWeaklyRegular_append_iff]
  refine ⟨hreg, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  have hsmul :
      (Ideal.ofList rs • (⊤ : Submodule R R)) = (Ideal.ofList rs : Ideal R) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [hsmul]
  exact regular_mod_kernel_of_domain φ (Ideal.ofList rs) hker f hf

/-- The three-generator principal-class conclusion with all algebraic
requirements visible: prefix regularity, whole prefix kernel, and a
nonzero final image in a domain. The nontrivial final quotient is
certified separately by the final genuine parametrization. -/
theorem regular_three_of_domain_prefix {R S T : Type*}
    [CommRing R] [CommRing S] [IsDomain S] [CommRing T] [Nontrivial T]
    (f₁ f₂ f₃ : R)
    (hprefix : RingTheory.Sequence.IsWeaklyRegular R [f₁, f₂])
    (φ : R →+* S) (hker : RingHom.ker φ = Ideal.ofList [f₁, f₂])
    (hthird : φ f₃ ≠ 0)
    (ψ : R →+* T) (hzero : ∀ f ∈ [f₁, f₂, f₃], ψ f = 0) :
    RingTheory.Sequence.IsRegular R [f₁, f₂, f₃] := by
  apply regular_of_weaklyRegular_in_kernel [f₁, f₂, f₃] _ ψ hzero
  simpa only [List.cons_append, List.nil_append] using
    weaklyRegular_append_of_domain_kernel [f₁, f₂] hprefix φ hker f₃ hthird

/-- Transport a genuine entire-kernel regular presentation through an
explicit ring equivalence. Adapted from the earlier stretched-CI helper;
neither regularity nor the whole-kernel requirement is weakened. -/
theorem hasCompleteIntersectionPresentation_of_equiv
    {K R ι : Type*} [Field K] [CommRing R] [Fintype ι]
    (n : ι → ℕ) (e : MvPolynomial ι K ≃+* R)
    (φ : R →+* Polynomial K) (rs : List R)
    (hlen : rs.length + 1 = Fintype.card ι)
    (hker : Ideal.ofList rs = RingHom.ker φ)
    (hreg : RingTheory.Sequence.IsRegular R rs)
    (heval : φ.comp e.toRingHom = MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.X ^ n i)) :
    Cyclotomic.HasCompleteIntersectionPresentation (K := K) n := by
  refine ⟨rs.map e.symm, by simpa using hlen, ?_, ?_⟩
  · change Ideal.ofList (rs.map e.symm.toRingHom) = _
    rw [← Ideal.map_ofList]
    ext p
    rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [hker] at hr
      change (MvPolynomial.eval₂Hom Polynomial.C
        (fun i => Polynomial.X ^ n i)) (e.symm r) = 0
      rw [← heval]
      simpa only [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] using hr
    · intro hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      rw [hker]
      change φ (e p) = 0
      have hh := RingHom.congr_fun heval p
      exact hh.trans hp
  · apply (e.symm.toAddEquiv.isRegular_congr
      (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr (fun r _ x => by
          change e.symm (r * x) = e.symm r * e.symm x
          exact e.symm.map_mul r x)))).mp hreg

/-- A variable permutation preserves the actual CI predicate. -/
theorem hasCompleteIntersectionPresentation_reindex {K : Type*} [Field K]
    (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (hci : Cyclotomic.HasCompleteIntersectionPresentation (K := K) n) :
    Cyclotomic.HasCompleteIntersectionPresentation (K := K) (fun i => n (e i)) := by
  obtain ⟨rs, hlen, hker, hreg⟩ := hci
  apply hasCompleteIntersectionPresentation_of_equiv (fun i => n (e i))
    (MvPolynomial.renameEquiv K e).toRingEquiv
    (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X ^ n i))
    rs hlen hker hreg
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [MvPolynomial.renameEquiv]
  · intro i
    simp [MvPolynomial.renameEquiv]

end E4.Classification

