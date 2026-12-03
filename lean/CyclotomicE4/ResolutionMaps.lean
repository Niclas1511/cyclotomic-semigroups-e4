import CyclotomicE4.Fibers

/-! The explicit minimal free resolution in Theorem 2.7 of `paper-e4.tex`.
The underlying free modules are written as finite products. Their grading shifts
are specified by weighted homogeneity of the entries of the differentials. -/

namespace CyclotomicE4.BresinskyData

open MvPolynomial

variable (p : BresinskyData) (K : Type*) [Field K]

/-- The polynomial ring in the four minimally generating variables. -/
abbrev ResolutionRing := MvPolynomial (Fin 4) K

/-- The map defining the monomial curve associated to the four weights. -/
noncomputable def resolutionPresentation : ResolutionRing K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (fun i => (Polynomial.X : Polynomial K) ^ p.n i)

/-- The defining ideal of the monomial curve in these coordinates. -/
noncomputable def resolutionIdeal : Ideal (ResolutionRing K) :=
  RingHom.ker (p.resolutionPresentation K).toRingHom

/-- The augmentation, with target the quotient by the defining ideal. -/
noncomputable def resolutionAugmentation :
    ResolutionRing K →ₗ[ResolutionRing K]
      ResolutionRing K ⧸ (p.resolutionIdeal K : Submodule (ResolutionRing K) (ResolutionRing K)) :=
  Submodule.mkQ _

/-- The five binomials in the order of the manuscript. -/
noncomputable def resolutionBinomial (i : Fin 5) : ResolutionRing K :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (p.left i)) 1 -
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (p.right i)) 1

/-- The alternating middle matrix, including the signs of Theorem 2.7. -/
noncomputable def resolutionMatrix : Matrix (Fin 5) (Fin 5) (ResolutionRing K) :=
  let zA : ResolutionRing K := X 2 ^ p.a 2
  let yA : ResolutionRing K := X 1 ^ p.a 1
  let wB : ResolutionRing K := X 3 ^ p.b 3
  let wA : ResolutionRing K := X 3 ^ p.a 3
  let xB : ResolutionRing K := X 0 ^ p.b 0
  let xA : ResolutionRing K := X 0 ^ p.a 0
  let yB : ResolutionRing K := X 1 ^ p.b 1
  let zB : ResolutionRing K := X 2 ^ p.b 2
  !![0, zA, 0, yA, wB;
     -zA, 0, -wA, 0, xB;
     0, wA, 0, xA, yB;
     -yA, 0, -xA, 0, zB;
     -wB, -xB, -yB, -zB, 0]

/-- The last shift, read off from the entry in row 1 and column 5. -/
def resolutionTopDegree : ℕ := p.degree 4 + p.cycleDegree

/-- The first differential is multiplication by the row of five binomials. -/
noncomputable def firstDifferential :
    (Fin 5 → ResolutionRing K) →ₗ[ResolutionRing K] ResolutionRing K :=
  Fintype.linearCombination (ResolutionRing K) (p.resolutionBinomial K)

/-- The second differential is multiplication by the displayed alternating matrix. -/
noncomputable def secondDifferential :
    (Fin 5 → ResolutionRing K) →ₗ[ResolutionRing K] (Fin 5 → ResolutionRing K) :=
  (p.resolutionMatrix K).mulVecLin

/-- The third differential is multiplication by the column of five binomials. -/
noncomputable def thirdDifferential :
    ResolutionRing K →ₗ[ResolutionRing K] (Fin 5 → ResolutionRing K) where
  toFun r i := r * p.resolutionBinomial K i
  map_add' r s := by
    ext i
    simp [add_mul]
  map_smul' r s := by
    ext i
    simp [smul_eq_mul, mul_assoc]

/-- The explicit graded resolution
`R(-D) → ⊕ᵢ R(-(D-dᵢ)) → ⊕ᵢ R(-dᵢ) → R → R/I_M`.
Exactness is asserted at every module, and reductions of the three
differentials modulo the homogeneous maximal ideal are zero. -/
structure IsExplicitMinimalResolution : Prop where
  exact_first :
    Function.Exact (p.firstDifferential K) (p.resolutionAugmentation K)
  exact_second :
    Function.Exact (p.secondDifferential K) (p.firstDifferential K)
  exact_third :
    Function.Exact (p.thirdDifferential K) (p.secondDifferential K)
  injective_last : Function.Injective (p.thirdDifferential K)
  surjective_augmentation : Function.Surjective (p.resolutionAugmentation K)
  positive_shifts : ∀ i, 0 < p.degree i ∧ p.degree i < p.resolutionTopDegree
  homogeneous_binomials : ∀ i,
    (p.resolutionBinomial K i).IsWeightedHomogeneous p.n (p.degree i)
  homogeneous_middle : ∀ i j, p.resolutionMatrix K i j ≠ 0 →
    ∃ d, p.degree i + d = p.resolutionTopDegree - p.degree j ∧
      (p.resolutionMatrix K i j).IsWeightedHomogeneous p.n d
  minimal_binomials : ∀ i, MvPolynomial.constantCoeff (p.resolutionBinomial K i) = 0
  minimal_middle : ∀ i j, MvPolynomial.constantCoeff (p.resolutionMatrix K i j) = 0

private theorem weight_of_vector (u : Fin 4 → ℕ) :
    Finsupp.weight p.n (Finsupp.equivFunOnFinite.symm u) = weightedDegree p.n u := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype]
  · simp [weightedDegree]
  · simp

theorem resolutionBinomial_homogeneous (i : Fin 5) :
    (p.resolutionBinomial K i).IsWeightedHomogeneous p.n (p.degree i) := by
  unfold resolutionBinomial
  apply (MvPolynomial.weightedHomogeneousSubmodule K p.n (p.degree i)).sub_mem
  · exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (p.weight_of_vector (p.left i))
  · exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _
      ((p.weight_of_vector (p.right i)).trans (p.homogeneous i).symm)

theorem resolution_degree_pos (i : Fin 5) : 0 < p.degree i := by
  fin_cases i <;>
    simp [degree, weightedDegree, leftExponents, Fin.sum_univ_four, p.a_pos, p.n_pos]

theorem resolutionBinomial_constantCoeff (i : Fin 5) :
    MvPolynomial.constantCoeff (p.resolutionBinomial K i) = 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  apply (p.resolutionBinomial_homogeneous K i).coeff_eq_zero
  simpa using (p.resolution_degree_pos i).ne

private theorem constantCoeff_X_pow_of_pos (i : Fin 4) (m : ℕ) (hm : 0 < m) :
    MvPolynomial.constantCoeff ((X i : ResolutionRing K) ^ m) = 0 := by
  simp [hm.ne']

theorem resolutionMatrix_constantCoeff (i j : Fin 5) :
    MvPolynomial.constantCoeff (p.resolutionMatrix K i j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [resolutionMatrix, constantCoeff_X_pow_of_pos, p.a_pos, p.b_pos]

theorem resolutionBinomial_ne_zero (i : Fin 5) : p.resolutionBinomial K i ≠ 0 := by
  let a := Finsupp.equivFunOnFinite.symm (p.left i)
  let b := Finsupp.equivFunOnFinite.symm (p.right i)
  have hab : a ≠ b := fun h => p.left_ne_right i (Finsupp.equivFunOnFinite.symm.injective h)
  intro h
  have hc := congrArg (MvPolynomial.coeff a) h
  simp [resolutionBinomial, MvPolynomial.coeff_monomial, a, b, Ne.symm hab] at hc

theorem thirdDifferential_injective : Function.Injective (p.thirdDifferential K) := by
  intro r s h
  exact mul_right_cancel₀ (p.resolutionBinomial_ne_zero K 0) (congrFun h 0)

private theorem weighted_neg {f : ResolutionRing K} {d : ℕ}
    (h : f.IsWeightedHomogeneous p.n d) : (-f).IsWeightedHomogeneous p.n d :=
  (MvPolynomial.weightedHomogeneousSubmodule K p.n d).neg_mem h

private theorem matrix_degree_aux (i j : Fin 5) (hnz : p.resolutionMatrix K i j ≠ 0) :
    ∃ d, p.degree i + d + p.degree j = p.resolutionTopDegree ∧
      (p.resolutionMatrix K i j).IsWeightedHomogeneous p.n d := by
  have h0 := p.homogeneous 0
  have h1 := p.homogeneous 1
  have h2 := p.homogeneous 2
  have h3 := p.homogeneous 3
  have h4 := p.homogeneous 4
  simp [weightedDegree, leftExponents, rightExponents, Fin.sum_univ_four, add_mul] at h0 h1 h2 h3 h4
  fin_cases i <;> fin_cases j
  all_goals simp [resolutionMatrix] at hnz ⊢
  all_goals
    first
    | refine ⟨_, ?_, (MvPolynomial.isWeightedHomogeneous_X K p.n _).pow _⟩
    | refine ⟨_, ?_, p.weighted_neg K ((MvPolynomial.isWeightedHomogeneous_X K p.n _).pow _)⟩
  all_goals
    simp [resolutionTopDegree, cycleDegree, cycleMonomial, degree, leftExponents, weightedDegree,
      Fin.sum_univ_four, add_mul]
    omega

theorem resolutionMatrix_homogeneous (i j : Fin 5) (hnz : p.resolutionMatrix K i j ≠ 0) :
    ∃ d, p.degree i + d = p.resolutionTopDegree - p.degree j ∧
      (p.resolutionMatrix K i j).IsWeightedHomogeneous p.n d := by
  obtain ⟨d, hdeg, hhom⟩ := p.matrix_degree_aux K i j hnz
  exact ⟨d, by omega, hhom⟩

theorem resolution_degree_lt_top (i : Fin 5) : p.degree i < p.resolutionTopDegree := by
  have h : ∀ i : Fin 5, ∃ j : Fin 5, p.resolutionMatrix ℚ i j ≠ 0 := by
    intro i
    fin_cases i
    · exact ⟨4, by simp [resolutionMatrix]⟩
    · exact ⟨4, by simp [resolutionMatrix]⟩
    · exact ⟨4, by simp [resolutionMatrix]⟩
    · exact ⟨4, by simp [resolutionMatrix]⟩
    · exact ⟨0, by simp [resolutionMatrix]⟩
  obtain ⟨j, hj⟩ := h i
  obtain ⟨d, hd, _⟩ := p.matrix_degree_aux ℚ i j hj
  have := p.resolution_degree_pos j
  omega

noncomputable def resolutionMonomial (u : Fin 4 → ℕ) : ResolutionRing K :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) 1

theorem resolutionMonomial_add (u v : Fin 4 → ℕ) :
    resolutionMonomial K (u + v) = resolutionMonomial K u * resolutionMonomial K v := by
  unfold resolutionMonomial
  rw [MvPolynomial.monomial_mul, one_mul]
  have h : Finsupp.equivFunOnFinite.symm (u + v) =
      Finsupp.equivFunOnFinite.symm u + Finsupp.equivFunOnFinite.symm v := by
    ext i
    simp [Finsupp.coe_equivFunOnFinite_symm]
  rw [h]

theorem presentation_monomial (u : Fin 4 → ℕ) :
    p.resolutionPresentation K (resolutionMonomial K u) =
      (Polynomial.X : Polynomial K) ^ weightedDegree p.n u := by
  unfold resolutionPresentation resolutionMonomial
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp only [map_one, one_mul, ← pow_mul, Finsupp.coe_equivFunOnFinite_symm]
  rw [Finset.prod_pow_eq_pow_sum, weightedDegree]
  congr 1
  simp [mul_comm]

private theorem relation_range (i : Fin 5) (w : Fin 4 → ℕ) :
    resolutionMonomial K (w + p.left i) - resolutionMonomial K (w + p.right i) ∈
      (p.firstDifferential K).range := by
  refine ⟨Pi.single i (resolutionMonomial K w), ?_⟩
  rw [firstDifferential, Fintype.linearCombination_apply_single, smul_eq_mul,
    resolutionMonomial_add, resolutionMonomial_add, ← mul_sub]
  rfl

private theorem markov_in_range (hm : p.Markov) {u v : Fin 4 → ℕ}
    (h : weightedDegree p.n u = weightedDegree p.n v) :
    resolutionMonomial K u - resolutionMonomial K v ∈ (p.firstDifferential K).range := by
  have path := hm h
  clear h
  induction path with
  | refl => simp
  | @tail v w hv hw ih =>
    have hedge : resolutionMonomial K v - resolutionMonomial K w ∈
        (p.firstDifferential K).range := by
      rcases hw with ⟨i, t, ⟨hv', hw'⟩ | ⟨hv', hw'⟩⟩ <;> rw [hv', hw']
      · exact p.relation_range K i t
      · simpa using (p.firstDifferential K).range.neg_mem (p.relation_range K i t)
    have sum := (p.firstDifferential K).range.add_mem ih hedge
    convert sum using 1
    abel

/-- Markov connectivity identifies the kernel of the parametrization with
the image of the displayed row of binomials. -/
theorem firstDifferential_exact (hm : p.Markov) :
    Function.Exact (p.firstDifferential K) (p.resolutionAugmentation K) := by
  classical
  rw [LinearMap.exact_iff, resolutionAugmentation, Submodule.ker_mkQ]
  apply le_antisymm
  · intro f hf
    change p.resolutionPresentation K f = 0 at hf
    let J := (p.firstDifferential K).range
    let proj := J.mkQ.restrictScalars K
    let repr : ℕ → Fin 4 → ℕ := fun m =>
      if h : ∃ u, weightedDegree p.n u = m then Classical.choose h else 0
    let lift : Polynomial K →ₗ[K] ResolutionRing K ⧸ J :=
      (Polynomial.basisMonomials K).constr K (fun d => proj (resolutionMonomial K (repr d)))
    have hc : lift.comp (p.resolutionPresentation K).toLinearMap = proj := by
      apply MvPolynomial.linearMap_ext
      intro d
      apply LinearMap.ext_ring
      let u : Fin 4 → ℕ := Finsupp.equivFunOnFinite d
      have hrep : weightedDegree p.n (repr (weightedDegree p.n u)) = weightedDegree p.n u := by
        have hu : ∃ v, weightedDegree p.n v = weightedDegree p.n u := ⟨u, rfl⟩
        have heq : repr (weightedDegree p.n u) = Classical.choose hu := dif_pos hu
        rw [heq]
        exact Classical.choose_spec hu
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      have hmono : resolutionMonomial K u = MvPolynomial.monomial d 1 := by
        simp [resolutionMonomial, u]
      rw [← hmono, presentation_monomial, ← Polynomial.monomial_one_right_eq_X_pow]
      have hbasis :
          (Polynomial.basisMonomials K) (weightedDegree p.n u) =
            Polynomial.monomial (weightedDegree p.n u) 1 := by simp
      rw [← hbasis]
      simp only [lift, Module.Basis.constr_basis]
      change J.mkQ _ = J.mkQ _
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact p.markov_in_range K hm hrep
    have hz := DFunLike.congr_fun hc f
    change lift (p.resolutionPresentation K f) = proj f at hz
    rw [hf, map_zero] at hz
    have hzero : (Submodule.Quotient.mk f : ResolutionRing K ⧸ J) = 0 := hz.symm
    exact (Submodule.Quotient.mk_eq_zero J).mp hzero
  · rintro _ ⟨v, rfl⟩
    change p.resolutionPresentation K (∑ i, v i * p.resolutionBinomial K i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hb : p.resolutionPresentation K (p.resolutionBinomial K i) = 0 := by
      change p.resolutionPresentation K
        (resolutionMonomial K (p.left i) - resolutionMonomial K (p.right i)) = 0
      rw [map_sub, presentation_monomial, presentation_monomial, p.homogeneous i, sub_self]
    rw [map_mul, hb, mul_zero]

private theorem resolutionMonomial_prod (u : Fin 4 → ℕ) :
    resolutionMonomial K u = ∏ i, (X i : ResolutionRing K) ^ u i := by
  unfold resolutionMonomial
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp

theorem resolutionBinomial_formula (i : Fin 5) :
    p.resolutionBinomial K i =
      (∏ j, (X j : ResolutionRing K) ^ p.left i j) -
        (∏ j, (X j : ResolutionRing K) ^ p.right i j) := by
  change resolutionMonomial K (p.left i) - resolutionMonomial K (p.right i) = _
  rw [resolutionMonomial_prod, resolutionMonomial_prod]

/-- The signed maps in the displayed sequence compose to zero at the first free
module of rank five. -/
theorem first_second_zero (v : Fin 5 → ResolutionRing K) :
    p.firstDifferential K (p.secondDifferential K v) = 0 := by
  simp [firstDifferential, Fintype.linearCombination_apply, smul_eq_mul, secondDifferential,
    dotProduct, resolutionBinomial_formula,
    resolutionMatrix, leftExponents, rightExponents, Fin.sum_univ_five, Fin.prod_univ_four,
    pow_add]
  ring

/-- The signed maps also compose to zero at the second free module of rank five. -/
theorem second_third_zero (v : ResolutionRing K) :
    p.secondDifferential K (p.thirdDifferential K v) = 0 := by
  funext i
  fin_cases i <;>
    simp [secondDifferential, thirdDifferential, dotProduct,
      resolutionBinomial_formula, resolutionMatrix, leftExponents, rightExponents,
      Fin.sum_univ_five, Fin.prod_univ_four, pow_add] <;> ring

end CyclotomicE4.BresinskyData
