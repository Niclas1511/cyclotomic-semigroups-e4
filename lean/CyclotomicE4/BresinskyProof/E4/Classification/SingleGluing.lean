module

public import CyclotomicE4.BresinskyProof.E4.Classification.PurePair
public import CyclotomicE4.BresinskyProof.E4.Classification.TriangularRegular

/-!
# Gluing a genuine three-generator CI to one additional generator

The numerical gluing data are explicit, and will have to be derived from
the semigroup in the pure-pair classification branch. This module proves
the algebraic transfer rather than assuming a whole new kernel.
-/

@[expose] public section
namespace E4.Classification.SingleGluing

open Cyclotomic NightResearch.MarkovConnectivity
open scoped BigOperators Classical

abbrev BaseVector := Fin 3 → ℕ
abbrev Vector := Fin 4 → ℕ

def liftBase (u : BaseVector) : Vector := Fin.cases 0 u

def basePart (u : Vector) : BaseVector := fun i => u i.succ

def generators (m : BaseVector) (d h : ℕ) : Vector :=
  Fin.cases h (fun i => d * m i)

@[simp] theorem liftBase_zero (u : BaseVector) : liftBase u 0 = 0 := rfl

@[simp] theorem liftBase_succ (u : BaseVector) (i : Fin 3) :
    liftBase u i.succ = u i := rfl

theorem liftBase_add (u v : BaseVector) : liftBase (u + v) = liftBase u + liftBase v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem liftBase_nsmul (k : ℕ) (u : BaseVector) :
    liftBase (k • u) = k • liftBase u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftBase]
  · rfl

theorem vector_decomposition (u : Vector) :
    u = liftBase (basePart u) + Pi.single 0 (u 0) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftBase]
  · simp [liftBase, basePart]

theorem weight_generators (m : BaseVector) (d h : ℕ) (u : Vector) :
    weight (generators m d h) u = d * weight m (basePart u) + h * u 0 := by
  simp only [weight, Fin.sum_univ_four, Fin.sum_univ_three, generators, basePart]
  change u 0 * h + u 1 * (d * m 0) + u 2 * (d * m 1) + u 3 * (d * m 2) =
    d * (u 1 * m 0 + u 2 * m 1 + u 3 * m 2) + h * u 0
  ring

theorem weight_lift (m : BaseVector) (d h : ℕ) (u : BaseVector) :
    weight (generators m d h) (liftBase u) = d * weight m u := by
  rw [weight_generators]
  have hbase : basePart (liftBase u) = u := rfl
  simp only [hbase, liftBase_zero, mul_zero, add_zero]

theorem base_weight_nsmul (m u : BaseVector) (k : ℕ) :
    weight m (k • u) = k * weight m u := by
  simp [weight, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The base moves are all genuine equal-weight pairs, not a presumed
Markov basis or a guessed presentation. -/
def BasePair (m : BaseVector) :=
  {p : BaseVector × BaseVector // weight m p.1 = weight m p.2}

def endpoints (m b : BaseVector) (d : ℕ) : Option (BasePair m) → Bool → Vector
  | none, false => Pi.single 0 d
  | none, true => liftBase b
  | some p, false => liftBase p.val.1
  | some p, true => liftBase p.val.2

theorem single_gluing_image_eq {G : Type*} [AddCommMonoid G]
    (m b : BaseVector) (d h : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hcop : Nat.Coprime d h) (hb : weight m b = h)
    (q : Vector →+ G)
    (hbase : ∀ u v : BaseVector, weight m u = weight m v →
      q (liftBase u) = q (liftBase v))
    (hlink : q (liftBase b) = q (Pi.single 0 d))
    (u v : Vector) (hw : weight (generators m d h) u =
      weight (generators m d h) v) : q u = q v := by
  have oriented : ∀ U V : Vector, ∀ k : ℕ,
      weight m (basePart U) = weight m (basePart V) + k * h →
      V 0 = U 0 + k * d → q U = q V := by
    intro U V k hA hB
    have hweight : weight m (basePart U) = weight m (basePart V + k • b) := by
      rw [weight_add, base_weight_nsmul, hb]
      exact hA
    have heq := hbase _ _ hweight
    rw [liftBase_add, liftBase_nsmul, map_add, map_nsmul, hlink] at heq
    have hU := congrArg q (vector_decomposition U)
    have hV := congrArg q (vector_decomposition V)
    rw [map_add, PurePair.map_single] at hU hV
    rw [hU, hV, heq, hB, PurePair.map_single]
    simp only [add_nsmul, mul_nsmul]
    rw [smul_comm k d]
    abel
  rw [weight_generators, weight_generators] at hw
  rcases PurePair.block_weight_difference d h _ _ _ _ hd hh hcop hw with
    ⟨k, hA, hB⟩ | ⟨k, hA, hB⟩
  · exact oriented u v k hA hB
  · exact (oriented v u k hA hB).symm

theorem fibers_connected (m b : BaseVector) (d h : ℕ)
    (hd : 0 < d) (hh : 0 < h) (hcop : Nat.Coprime d h) (hb : weight m b = h)
    (u v : Vector) (hw : weight (generators m d h) u =
      weight (generators m d h) v) :
    Relation.ReflTransGen (TranslatedMove (endpoints m b d)) u v := by
  let E := endpoints m b d
  let q := (endpointCongruence E).mk'
  have hbase : ∀ U V : BaseVector, weight m U = weight m V →
      q (liftBase U) = q (liftBase V) := by
    intro U V hwUV
    exact PurePair.quotient_endpoint_relation E (some ⟨(U, V), hwUV⟩)
  have hlink : q (liftBase b) = q (Pi.single 0 d) :=
    (PurePair.quotient_endpoint_relation E none).symm
  have heq := single_gluing_image_eq m b d h hd hh hcop hb q hbase hlink u v hw
  exact reachable_of_endpointCongruence E ((AddCon.eq (endpointCongruence E)).mp heq)

theorem endpoints_homogeneous (m b : BaseVector) (d h : ℕ)
    (hb : weight m b = h) (j : Option (BasePair m)) :
    weight (generators m d h) (endpoints m b d j false) =
      weight (generators m d h) (endpoints m b d j true) := by
  cases j with
  | none => simp only [endpoints, weight_lift, weight_single, generators,
      Fin.cases_zero, hb]
  | some p => simpa only [endpoints, weight_lift] using congrArg (d * ·) p.property

noncomputable def gluingIdeal (K : Type*) [CommRing K]
    (m b : BaseVector) (d : ℕ) : Ideal (MvPolynomial (Fin 4) K) :=
  endpointIdeal K (PurePair.exponentEndpoints (endpoints m b d))

theorem monomial_kernel (K : Type*) [CommRing K] (m b : BaseVector) (d h : ℕ)
    (hd : 0 < d) (hh : 0 < h) (hcop : Nat.Coprime d h) (hb : weight m b = h) :
    RingHom.ker (monomialParametrization K (generators m d h)) =
      gluingIdeal K m b d := by
  apply BinomialKernel.monomial_kernel_eq_endpointIdeal_of_connected
  · intro j
    change weight (generators m d h) (exponentVector (endpoints m b d j false)) =
      weight (generators m d h) (exponentVector (endpoints m b d j true))
    simpa only [weight, exponentVector_apply] using endpoints_homogeneous m b d h hb j
  · intro u v huv
    have hvec : weight (generators m d h) (u : Vector) =
        weight (generators m d h) (v : Vector) := huv
    have hpath := PurePair.vectorReach_to_exponentReach (endpoints m b d)
      (fibers_connected m b d h hd hh hcop hb u v hvec)
    simpa only [BinomialKernel.exponentVector_coe] using hpath

theorem polynomial_kernel (K : Type*) [CommRing K] (m b : BaseVector) (d h : ℕ)
    (hd : 0 < d) (hh : 0 < h) (hcop : Nat.Coprime d h) (hb : weight m b = h) :
    RingHom.ker (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => Polynomial.X ^ generators m d h i) :
      MvPolynomial (Fin 4) K →+* Polynomial K) = gluingIdeal K m b d := by
  rw [← PurePair.polynomialParametrization_eq_eval, polynomialParametrization_ker]
  exact monomial_kernel K m b d h hd hh hcop hb

noncomputable def baseExponent (u : BaseVector) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm u

@[simp] theorem baseExponent_apply (u : BaseVector) (i : Fin 3) :
    baseExponent u i = u i := rfl

theorem baseExponent_coe (u : Fin 3 →₀ ℕ) : baseExponent (u : BaseVector) = u := by
  ext i
  rfl

noncomputable def baseEmbedding (K : Type*) [CommRing K] :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 4) K :=
  (MvPolynomial.rename Fin.succ).toRingHom

theorem exponent_lift (u : BaseVector) :
    Finsupp.mapDomain Fin.succ (baseExponent u) = exponentVector (liftBase u) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Finsupp.mapDomain_of_not_mem_image_support]
    · rfl
    · rintro ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj
  · rw [Finsupp.mapDomain_apply (Fin.succ_injective 3)]
    rfl

theorem baseEmbedding_monomial (K : Type*) [CommRing K] (u : BaseVector) :
    baseEmbedding K (MvPolynomial.monomial (baseExponent u) 1) =
      MvPolynomial.monomial (exponentVector (liftBase u)) 1 := by
  change MvPolynomial.rename Fin.succ (MvPolynomial.monomial (baseExponent u) 1) = _
  rw [MvPolynomial.rename_monomial, exponent_lift]

noncomputable def linkPolynomial (K : Type*) [CommRing K] (b : BaseVector) (d : ℕ) :
    MvPolynomial (Fin 4) K :=
  MvPolynomial.X 0 ^ d - baseEmbedding K (MvPolynomial.monomial (baseExponent b) 1)

theorem connecting_binomial (K : Type*) [CommRing K] (m b : BaseVector) (d : ℕ) :
    endpointBinomial K (PurePair.exponentEndpoints (endpoints m b d)) none =
      linkPolynomial K b d := by
  change MvPolynomial.monomial (exponentVector (Pi.single 0 d)) 1 -
    MvPolynomial.monomial (exponentVector (liftBase b)) 1 = _
  rw [linkPolynomial, baseEmbedding_monomial]
  congr 1
  have he : exponentVector (Pi.single 0 d) = Finsupp.single 0 d := by
    ext i
    simp [exponentVector_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [he]
  exact MvPolynomial.X_pow_eq_monomial.symm

theorem base_binomial_mem_kernel (K : Type*) [CommRing K]
    (m : BaseVector) (u v : BaseVector) (hw : weight m u = weight m v) :
    MvPolynomial.monomial (baseExponent u) (1 : K) -
      MvPolynomial.monomial (baseExponent v) 1 ∈
        RingHom.ker (BinomialKernel.toricParametrization K m) := by
  rw [BinomialKernel.toric_kernel_eq_span_binomials]
  apply Ideal.subset_span
  refine ⟨baseExponent u, baseExponent v, ?_, rfl⟩
  exact hw

/-- All lifted base relations are identified with the actual whole base
kernel; this is independent of any selected finite base presentation. -/
theorem gluingIdeal_eq_mapped_kernel (K : Type*) [CommRing K]
    (m b : BaseVector) (d : ℕ) :
    gluingIdeal K m b d =
      (RingHom.ker (BinomialKernel.toricParametrization K m)).map (baseEmbedding K) ⊔
        Ideal.span {linkPolynomial K b d} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨j, rfl⟩
    cases j with
    | none =>
        rw [connecting_binomial]
        apply (show Ideal.span {linkPolynomial K b d} ≤ _ from le_sup_right)
        exact Ideal.subset_span (Set.mem_singleton _)
    | some pair =>
        have hp := Ideal.mem_map_of_mem (baseEmbedding K)
          (base_binomial_mem_kernel K m pair.val.1 pair.val.2 pair.property)
        have he : baseEmbedding K
            (MvPolynomial.monomial (baseExponent pair.val.1) 1 -
              MvPolynomial.monomial (baseExponent pair.val.2) 1) =
            endpointBinomial K (PurePair.exponentEndpoints (endpoints m b d)) (some pair) := by
          rw [map_sub, baseEmbedding_monomial, baseEmbedding_monomial]
          rfl
        apply (show (RingHom.ker (BinomialKernel.toricParametrization K m)).map
          (baseEmbedding K) ≤ _ from le_sup_left)
        exact he ▸ hp
  · apply sup_le
    · rw [Ideal.map_le_iff_le_comap, BinomialKernel.toric_kernel_eq_span_binomials]
      apply Ideal.span_le.mpr
      rintro p ⟨u, v, huv, rfl⟩
      simp only [Ideal.coe_comap, Set.mem_preimage]
      have hu : baseExponent (u : BaseVector) = u := baseExponent_coe u
      have hv : baseExponent (v : BaseVector) = v := baseExponent_coe v
      rw [← hu, ← hv, map_sub, baseEmbedding_monomial, baseEmbedding_monomial]
      apply Ideal.subset_span
      exact ⟨some ⟨((u : BaseVector), (v : BaseVector)), huv⟩, rfl⟩
    · apply Ideal.span_le.mpr
      intro p hp
      have hp' : p = linkPolynomial K b d := Set.mem_singleton_iff.mp hp
      subst p
      rw [← connecting_binomial K m b d]
      exact Ideal.subset_span ⟨none, rfl⟩

noncomputable def presentation (K : Type*) [CommRing K]
    (rs : List (MvPolynomial (Fin 3) K)) (b : BaseVector) (d : ℕ) :
    List (MvPolynomial (Fin 4) K) :=
  rs.map (baseEmbedding K) ++ [linkPolynomial K b d]

theorem presentation_ideal (K : Type*) [CommRing K]
    (m b : BaseVector) (d : ℕ) (rs : List (MvPolynomial (Fin 3) K))
    (hker : Ideal.ofList rs = RingHom.ker (BinomialKernel.toricParametrization K m)) :
    Ideal.ofList (presentation K rs b d) = gluingIdeal K m b d := by
  rw [gluingIdeal_eq_mapped_kernel, presentation, Ideal.ofList_append,
    Ideal.ofList_singleton, ← Ideal.map_ofList, hker]

theorem baseEmbedding_equiv (K : Type*) [CommRing K]
    (p : MvPolynomial (Fin 3) K) :
    MvPolynomial.finSuccEquiv K 3 (baseEmbedding K p) = Polynomial.C p := by
  have he : (MvPolynomial.finSuccEquiv K 3).toRingHom.comp (baseEmbedding K) =
      (Polynomial.C : MvPolynomial (Fin 3) K →+* Polynomial (MvPolynomial (Fin 3) K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [baseEmbedding, MvPolynomial.finSuccEquiv_apply]
    · intro i
      simp [baseEmbedding, MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun he p

theorem presentation_map_equiv (K : Type*) [CommRing K]
    (rs : List (MvPolynomial (Fin 3) K)) (b : BaseVector) (d : ℕ) :
    (presentation K rs b d).map (MvPolynomial.finSuccEquiv K 3) =
      rs.map (Polynomial.C : MvPolynomial (Fin 3) K →+*
        Polynomial (MvPolynomial (Fin 3) K)) ++
      [Polynomial.X ^ d - Polynomial.C (MvPolynomial.monomial (baseExponent b) 1)] := by
  simp only [presentation, List.map_append, List.map_map, List.map_cons, List.map_nil,
    linkPolynomial, map_sub, map_pow, MvPolynomial.finSuccEquiv_X_zero]
  simp only [Function.comp_def, baseEmbedding_equiv]

/-- Adding the monic gluing equation preserves genuine regularity;
properness follows from the proved monic extension theorem. -/
theorem presentation_regular (K : Type*) [CommRing K]
    (rs : List (MvPolynomial (Fin 3) K))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) K) rs)
    (b : BaseVector) (d : ℕ) (hd : d ≠ 0) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K) (presentation K rs b d) := by
  let e := MvPolynomial.finSuccEquiv K 3
  have hreg' := TriangularRegular.regular_map_C_append_monic rs hreg
    (MvPolynomial.monomial (baseExponent b) 1) d hd
  have hmapped : RingTheory.Sequence.IsRegular
      (Polynomial (MvPolynomial (Fin 3) K)) ((presentation K rs b d).map e) := by
    rw [presentation_map_equiv]
    exact hreg'
  apply (e.toAddEquiv.isRegular_congr (as := presentation K rs b d)
    (bs := (presentation K rs b d).map e) ?_).mpr hmapped
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro r _ x
  exact e.map_mul r x

/-- Genuine single-generator gluing of an arbitrary three-generator CI.
The numerical membership and primitive scaling are visible inputs; the
whole new kernel and the regular sequence are constructed here. -/
theorem completeIntersection (K : Type*) [Field K]
    (m b : BaseVector) (d h : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hcop : Nat.Coprime d h) (hb : weight m b = h)
    (hCI : HasCompleteIntersectionPresentation (K := K) m) :
    HasCompleteIntersectionPresentation (K := K) (generators m d h) := by
  obtain ⟨rs, hlen, hker, hreg⟩ := hCI
  refine ⟨presentation K rs b d, ?_, ?_, presentation_regular K rs hreg b d (by omega)⟩
  · have hlen' : rs.length + 1 = 3 := hlen
    simp only [presentation, List.length_append, List.length_map,
      List.length_singleton, Fintype.card_fin]
    omega
  · rw [presentation_ideal K m b d rs hker]
    exact (polynomial_kernel K m b d h hd hh hcop hb).symm

end E4.Classification.SingleGluing
