import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-! Monic relations in distinct variables for the exactness argument. -/

namespace CyclotomicE4

open MvPolynomial

variable (K : Type*) [CommRing K]

/-- The homogeneous relation of the `i`th variable with the last variable. -/
noncomputable def resolutionRegularRelation (n : Fin 4 → ℕ) (i : Fin 4) : MvPolynomial (Fin 4) K :=
  X i ^ n 3 - X 3 ^ n i

private noncomputable def splitVariable (i : Fin 4) :
    MvPolynomial (Fin 4) K ≃ₐ[K] Polynomial (MvPolynomial {j : Fin 4 // j ≠ i} K) :=
  (renameEquiv K (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft K _)

private theorem splitVariable_self (i : Fin 4) :
    splitVariable K i (X i) = Polynomial.X := by
  simp [splitVariable]

private theorem splitVariable_ne {i j : Fin 4} (hji : j ≠ i) :
    splitVariable K i (X j) = Polynomial.C (X ⟨j, hji⟩) := by
  simp [splitVariable, Equiv.optionSubtypeNe_symm_of_ne hji]

private theorem splitVariable_relation_monic (n : Fin 4 → ℕ) (hn : 0 < n 3)
    {i : Fin 4} (hbase : 3 ≠ i) :
    (splitVariable K i (resolutionRegularRelation K n i)).Monic := by
  rw [resolutionRegularRelation, map_sub, map_pow, map_pow, splitVariable_self,
    splitVariable_ne K hbase, ← Polynomial.C_pow]
  exact Polynomial.monic_X_pow_sub_C _ hn.ne'

/-- The first relation is nonzero. -/
theorem resolutionRegularRelation_ne_zero [Nontrivial K] (n : Fin 4 → ℕ)
    (hn : 0 < n 3) : resolutionRegularRelation K n 0 ≠ 0 := by
  intro h
  have hm := splitVariable_relation_monic K n hn (i := 0) (by decide)
  rw [h, map_zero] at hm
  exact hm.ne_zero rfl

/-- The other relations have constant coefficients in the chosen variable.
After quotienting the coefficient ring by those constants, the chosen relation
is still monic, so it can be canceled. -/
private theorem regular_mod_preceding (n : Fin 4 → ℕ) (hn : 0 < n 3)
    {i : Fin 4} (hbase : 3 ≠ i) (s : Set (Fin 4)) (hi : i ∉ s)
    {f : MvPolynomial (Fin 4) K} :
    resolutionRegularRelation K n i * f ∈ Ideal.span (resolutionRegularRelation K n '' s) →
      f ∈ Ideal.span (resolutionRegularRelation K n '' s) := by
  let E := splitVariable K i
  let A := MvPolynomial {j : Fin 4 // j ≠ i} K
  let I := Ideal.span (resolutionRegularRelation K n '' s)
  let J := I.map E.toRingHom
  let I₀ := J.comap (Polynomial.C : A →+* Polynomial A)
  have hconst {j : Fin 4} (hj : j ≠ i) :
      E (resolutionRegularRelation K n j) =
        Polynomial.C ((X ⟨j, hj⟩ : A) ^ n 3 - X ⟨3, hbase⟩ ^ n j) := by
    simp only [E, resolutionRegularRelation, map_sub, map_pow, splitVariable_ne K hj,
      splitVariable_ne K hbase]
  have hJ : I₀.map Polynomial.C = J := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
    change (Ideal.span (resolutionRegularRelation K n '' s)).map E.toRingHom ≤
      I₀.map Polynomial.C
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    change E (resolutionRegularRelation K n j) ∈ I₀.map Polynomial.C
    rw [hconst hji]
    apply Ideal.mem_map_of_mem
    change Polynomial.C _ ∈ I.map E.toRingHom
    rw [← hconst hji]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  let φ := Polynomial.mapRingHom (Ideal.Quotient.mk I₀)
  have hker : RingHom.ker φ = J := by
    change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk I₀)) = J
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker, hJ]
  have hmem (g : MvPolynomial (Fin 4) K) : g ∈ I ↔ φ (E g) = 0 := by
    rw [← RingHom.mem_ker, hker]
    change g ∈ I ↔ E.toRingHom g ∈ I.map E.toRingHom
    rw [Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective]
    exact ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨x, hx, he⟩ => E.injective he ▸ hx⟩
  intro h
  apply (hmem f).2
  have hg := (hmem _).1 h
  rw [map_mul, map_mul] at hg
  have hm : (φ (E (resolutionRegularRelation K n i))).Monic :=
    (splitVariable_relation_monic K n hn hbase).map (Ideal.Quotient.mk I₀)
  exact hm.mul_right_eq_zero_iff.mp hg

/-- The second relation can be canceled modulo the first. -/
theorem relation_two_mul_mem_span_one (n : Fin 4 → ℕ) (hn : 0 < n 3)
    {f : MvPolynomial (Fin 4) K} :
    resolutionRegularRelation K n 1 * f ∈ Ideal.span {resolutionRegularRelation K n 0} →
      f ∈ Ideal.span {resolutionRegularRelation K n 0} := by
  simpa using (regular_mod_preceding K n hn (i := 1) (by decide) {0} (by decide) (f := f))

/-- The third relation can be canceled modulo the first two. -/
theorem relation_three_mul_mem_span_two (n : Fin 4 → ℕ) (hn : 0 < n 3)
    {f : MvPolynomial (Fin 4) K} :
    resolutionRegularRelation K n 2 * f ∈
      Ideal.span {resolutionRegularRelation K n 0, resolutionRegularRelation K n 1} →
    f ∈ Ideal.span {resolutionRegularRelation K n 0, resolutionRegularRelation K n 1} := by
  simpa only [Set.image_pair] using
    (regular_mod_preceding K n hn (i := 2) (by decide) {0, 1} (by decide) (f := f))

end CyclotomicE4
