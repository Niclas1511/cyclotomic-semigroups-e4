module

public import CyclotomicE4.BresinskyProof.E4.Classification.ParameterKernel
public import CyclotomicE4.BresinskyProof.E4.Classification.ParameterOrder
public import CyclotomicE4.BresinskyProof.E4.Classification.TriangularRegular

/-!
# The common-parameter case is an actual complete intersection

Every hypothesis concerns the semigroup and its intrinsic critical witnesses.
The ordering, the whole-kernel presentation, and the regular sequence are
derived, rather than supplied as classification inputs.
-/

@[expose] public section
namespace E4.Classification.CommonParameterCI

open Cyclotomic Cyclotomic.Stretched NightResearch.MarkovConnectivity
open scoped BigOperators Classical

abbrev Vector := Fin 4 → ℕ

/-- Extend the order of the three other variables, keeping parameter zero. -/
def extendOrder (e : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv 3).trans ((Equiv.optionCongr e).trans (finSuccEquiv 3).symm)

@[simp] theorem extendOrder_zero (e : Equiv.Perm (Fin 3)) : extendOrder e 0 = 0 := by
  simp [extendOrder, Equiv.optionCongr]

@[simp] theorem extendOrder_succ (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    extendOrder e i.succ = (e i).succ := by
  simp [extendOrder, Equiv.optionCongr]

@[simp] theorem extendOrder_one (e : Equiv.Perm (Fin 3)) :
    extendOrder e 1 = (e 0).succ := extendOrder_succ e 0

@[simp] theorem extendOrder_two (e : Equiv.Perm (Fin 3)) :
    extendOrder e 2 = (e 1).succ := extendOrder_succ e 1

@[simp] theorem extendOrder_three (e : Equiv.Perm (Fin 3)) :
    extendOrder e 3 = (e 2).succ := extendOrder_succ e 2

theorem vectorMonomial_eq_prod (K : Type*) [CommRing K] (u : Vector) :
    MvPolynomial.monomial (exponentVector u) (1 : K) =
      ∏ j, (MvPolynomial.X j : MvPolynomial (Fin 4) K) ^ u j := by
  have he : Finsupp.indicator Finset.univ (fun j _ => u j) = exponentVector u := by
    ext j
    simp [Finsupp.indicator, exponentVector_apply]
  rw [← he, ← MvPolynomial.prod_X_pow]

theorem vectorMonomial_ordered (K : Type*) [CommRing K] (u : Vector)
    (e : Equiv.Perm (Fin 3)) :
    MvPolynomial.monomial (exponentVector u) (1 : K) =
      MvPolynomial.X 0 ^ u 0 *
      MvPolynomial.X (e 0).succ ^ u (e 0).succ *
      MvPolynomial.X (e 1).succ ^ u (e 1).succ *
      MvPolynomial.X (e 2).succ ^ u (e 2).succ := by
  rw [vectorMonomial_eq_prod]
  have hr : (∏ j, (MvPolynomial.X (extendOrder e j) : MvPolynomial (Fin 4) K) ^
      u (extendOrder e j)) = ∏ j, (MvPolynomial.X j : MvPolynomial (Fin 4) K) ^ u j :=
    Fintype.prod_equiv (extendOrder e) _ _ (fun _ => rfl)
  rw [← hr]
  simp [Fin.prod_univ_succ, mul_assoc]

theorem vectorMonomial_single (K : Type*) [CommRing K] (i : Fin 4) (k : ℕ) :
    MvPolynomial.monomial (exponentVector (Pi.single i k)) (1 : K) =
      MvPolynomial.X i ^ k := by
  have he : exponentVector (Pi.single i k) = Finsupp.single i k := by
    ext j
    simp [exponentVector_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [he, MvPolynomial.X_pow_eq_monomial]

/-- Critical binomials listed in the derived order. -/
noncomputable def orderedBinomial (K : Type*) [CommRing K]
    (n : Vector) (w : Fin 4 → Vector) (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    MvPolynomial (Fin 4) K :=
  endpointBinomial K (ParameterKernel.exponentEndpoints n 0 w)
    ⟨(e i).succ, Fin.succ_ne_zero _⟩

noncomputable def orderedList (K : Type*) [CommRing K]
    (n : Vector) (w : Fin 4 → Vector) (e : Equiv.Perm (Fin 3)) :
    List (MvPolynomial (Fin 4) K) :=
  [orderedBinomial K n w e 0, orderedBinomial K n w e 1, orderedBinomial K n w e 2]

theorem orderedList_ideal (K : Type*) [CommRing K]
    (n : Vector) (w : Fin 4 → Vector) (e : Equiv.Perm (Fin 3)) :
    Ideal.ofList (orderedList K n w e) =
      endpointIdeal K (ParameterKernel.exponentEndpoints n 0 w) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro f hf
    simp only [orderedList, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals exact Ideal.subset_span ⟨_, rfl⟩
  · apply Ideal.span_le.mpr
    rintro f ⟨i, rfl⟩
    have hex : ∃ j : Fin 3, i.val = (e j).succ := by
      have hi : ∃ k : Fin 3, i.val = k.succ := by
        exact ⟨i.val.pred i.property, (Fin.succ_pred i.val i.property).symm⟩
      obtain ⟨k, hk⟩ := hi
      exact ⟨e.symm k, by simpa using hk⟩
    obtain ⟨j, hj⟩ := hex
    have hindex : i = ⟨(e j).succ, Fin.succ_ne_zero _⟩ := Subtype.ext hj
    rw [hindex]
    apply Ideal.subset_span
    change orderedBinomial K n w e j ∈ orderedList K n w e
    fin_cases j <;> simp [orderedList]

theorem orderedBinomial_eq (K : Type*) [CommRing K]
    (n : Vector) (w : Fin 4 → Vector) (e : Equiv.Perm (Fin 3)) (i : Fin 3) :
    orderedBinomial K n w e i =
      MvPolynomial.X (e i).succ ^ criticalExponent n (e i).succ -
      MvPolynomial.monomial (exponentVector (w (e i).succ)) 1 := by
  unfold orderedBinomial endpointBinomial ParameterKernel.exponentEndpoints
    ParameterKernel.endpoints
  change MvPolynomial.monomial
    (exponentVector (Pi.single (e i).succ (criticalExponent n (e i).succ))) 1 -
    MvPolynomial.monomial (exponentVector (w (e i).succ)) 1 = _
  rw [vectorMonomial_single]

/-- The triangular equations before the invertible variable renaming. -/
noncomputable def triangularList (K : Type*) [CommRing K]
    (n : Vector) (w : Fin 4 → Vector) (e : Equiv.Perm (Fin 3)) :
    List (MvPolynomial (Fin 4) K) :=
  TriangularRegular.triangularBinomials K
    (criticalExponent n (e 0).succ) (criticalExponent n (e 1).succ)
    (criticalExponent n (e 2).succ) (w (e 0).succ 0)
    (w (e 1).succ 0) (w (e 1).succ (e 0).succ)
    (w (e 2).succ 0) (w (e 2).succ (e 0).succ) (w (e 2).succ (e 1).succ)

/-- Numerical dependency order gives the exact polynomial list, including
every exponent and coefficient, through an explicit variable automorphism. -/
theorem orderedList_eq_map_triangular (K : Type*) [CommRing K]
    (n : Vector) (w : Fin 4 → Vector) (e : Equiv.Perm (Fin 3))
    (htri : ∀ i j, 0 < w (e i).succ (e j).succ → j < i) :
    orderedList K n w e =
      (triangularList K n w e).map (MvPolynomial.renameEquiv K (extendOrder e)) := by
  have hz : ∀ i j, i ≤ j → w (e i).succ (e j).succ = 0 := by
    intro i j hij
    by_contra h
    have hlt := htri i j (Nat.pos_of_ne_zero h)
    omega
  have h0 : orderedBinomial K n w e 0 =
      MvPolynomial.X (e 0).succ ^ criticalExponent n (e 0).succ -
        MvPolynomial.X 0 ^ w (e 0).succ 0 := by
    rw [orderedBinomial_eq, vectorMonomial_ordered K _ e]
    simp only [hz 0 0 (by decide), hz 0 1 (by decide), hz 0 2 (by decide),
      pow_zero, mul_one]
  have h1 : orderedBinomial K n w e 1 =
      MvPolynomial.X (e 1).succ ^ criticalExponent n (e 1).succ -
        MvPolynomial.X 0 ^ w (e 1).succ 0 *
        MvPolynomial.X (e 0).succ ^ w (e 1).succ (e 0).succ := by
    rw [orderedBinomial_eq, vectorMonomial_ordered K _ e]
    simp only [hz 1 1 (by decide), hz 1 2 (by decide), pow_zero, mul_one]
  have h2 : orderedBinomial K n w e 2 =
      MvPolynomial.X (e 2).succ ^ criticalExponent n (e 2).succ -
        MvPolynomial.X 0 ^ w (e 2).succ 0 *
        MvPolynomial.X (e 0).succ ^ w (e 2).succ (e 0).succ *
        MvPolynomial.X (e 1).succ ^ w (e 2).succ (e 1).succ := by
    rw [orderedBinomial_eq, vectorMonomial_ordered K _ e]
    simp only [hz 2 2 (by decide), pow_zero, mul_one]
  simp only [orderedList, triangularList, TriangularRegular.triangularBinomials,
    List.map_cons, List.map_nil, map_sub, map_pow, map_mul,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    extendOrder_zero, extendOrder_one, extendOrder_two, extendOrder_three, h0, h1, h2]

theorem orderedList_regular (K : Type*) [CommRing K] [Nontrivial K]
    (n : Vector) (hn : ∀ i, 0 < n i) (w : Fin 4 → Vector)
    (e : Equiv.Perm (Fin 3))
    (htri : ∀ i j, 0 < w (e i).succ (e j).succ → j < i) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K) (orderedList K n w e) := by
  have hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K)
      (triangularList K n w e) :=
    TriangularRegular.triangular_binomials_regular K _ _ _ _ _ _ _ _ _
      (criticalExponent_pos n hn (e 0).succ).ne'
      (criticalExponent_pos n hn (e 1).succ).ne'
      (criticalExponent_pos n hn (e 2).succ).ne'
  let E := MvPolynomial.renameEquiv K (extendOrder e)
  have hmap : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 4) K)
      ((triangularList K n w e).map E) := by
    apply (E.toAddEquiv.isRegular_congr
      (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr (fun f _ x => E.map_mul f x)))).mp hreg
  rw [orderedList_eq_map_triangular K n w e htri]
  exact hmap

theorem polynomialParametrization_eq_eval (K : Type*) [CommRing K] (n : Vector) :
    polynomialParametrization K n =
      MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X ^ n i) := by
  exact (BinomialKernel.toricParametrization_eq_polynomialMonomialMap K n).symm

/-- Bresinsky's common-parameter case, with the actual complete-intersection
predicate: a regular sequence of length three generates the entire kernel. -/
theorem common_parameter_completeIntersection (K : Type*) [Field K]
    (n : Vector) (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc)
    (hcover : CriticalParameterCover n 0) :
    HasCompleteIntersectionPresentation (K := K) n := by
  let w : Fin 4 → Vector := fun i =>
    if hip : i ≠ 0 then Classical.choose (hcover i hip) else 0
  have hself : ∀ i, w i i = 0 := by
    intro i
    by_cases hip : i ≠ 0
    · simp only [w, dif_pos hip]
      exact (Classical.choose_spec (hcover i hip)).1
    · simp only [w, dif_neg hip, Pi.zero_apply]
  have hw : ∀ i, i ≠ 0 → weight n (w i) = criticalExponent n i * n i := by
    intro i hip
    simp only [w, dif_pos hip]
    exact (Classical.choose_spec (hcover i hip)).2.1
  have hwp : ∀ i, i ≠ 0 → 0 < w i 0 := by
    intro i hip
    simp only [w, dif_pos hip]
    exact (Classical.choose_spec (hcover i hip)).2.2
  obtain ⟨e, he⟩ := parameter_dependencies_triangular n hc hgap hn hsym hcover w
    hself hw hwp
  refine ⟨orderedList K n w e, by simp [orderedList], ?_,
    orderedList_regular K n hn w e he⟩
  rw [orderedList_ideal]
  have hker := ParameterKernel.polynomial_kernel_eq_three_critical K n hc hgap
    hn hsym 0 hcover w hw hwp
  rw [polynomialParametrization_eq_eval] at hker
  exact hker.symm

theorem common_parameter_completeIntersection_of_minimal (K : Type*) [Field K]
    (n : Vector) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hcover : CriticalParameterCover n 0) :
    HasCompleteIntersectionPresentation (K := K) n :=
  common_parameter_completeIntersection K n hc
    ⟨1, one_not_generated_of_minimal n hn hminimal⟩ hn hsym hcover

end E4.Classification.CommonParameterCI
