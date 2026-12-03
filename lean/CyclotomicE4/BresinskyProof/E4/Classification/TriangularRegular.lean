module

public import CyclotomicE4.BresinskyProof.E4.Classification.RegularPresentation

/-!
# Genuine regular sequences from triangular monic equations

The successive equations are monic in a new variable, with arbitrary right
hand side in the earlier variables. Regularity is proved by coefficientwise
cancellation in polynomial rings over actual quotient rings. A successive
adjoined-root quotient proves properness, without assuming any presentation
of a toric kernel or a regularity hypothesis on the triangular equations.
-/

@[expose] public section

namespace E4.Classification.TriangularRegular

open Polynomial
open scoped Pointwise

theorem constant_regular_mod_extended_ideal {R : Type*} [CommRing R]
    (I : Ideal R) (a : R) (ha : IsSMulRegular (R ⧸ I) a) :
    IsSMulRegular (R[X] ⧸ I.map (C : R →+* R[X])) (C a) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at ha ⊢
  intro p hp
  rw [Ideal.mem_map_C_iff] at hp ⊢
  intro k
  apply ha
  simpa only [smul_eq_mul, coeff_C_mul] using hp k

/-- A monic equation in a new variable is regular modulo every ideal
extended from the coefficient ring. -/
theorem monic_regular_mod_extended_ideal {R : Type*} [CommRing R]
    (I : Ideal R) (a : R) (h : ℕ) (hh : h ≠ 0) :
    IsSMulRegular (R[X] ⧸ I.map (C : R →+* R[X])) (X ^ h - C a : R[X]) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  rw [Ideal.mem_map_C_iff] at hp ⊢
  have hm : ((X ^ h - C a) * p).map (Ideal.Quotient.mk I) = 0 := by
    ext k
    simpa only [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] using
      (show (((X ^ h - C a) * p).coeff k) ∈ I from by
        simpa only [smul_eq_mul] using hp k)
  have hz : p.map (Ideal.Quotient.mk I) = 0 := by
    have hr := (monic_X_pow_sub_C ((Ideal.Quotient.mk I) a) hh).isRegular.left
    apply hr
    simpa using hm
  intro k
  have hk := congrArg (fun q : (R ⧸ I)[X] => q.coeff k) hz
  simpa only [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] using hk

/-- Polynomial extension preserves weak regularity, proved one coefficient
at a time rather than assumed as a flatness consequence. -/
theorem weaklyRegular_map_C {R : Type*} [CommRing R]
    (rs : List R) (hrs : RingTheory.Sequence.IsWeaklyRegular R rs) :
    RingTheory.Sequence.IsWeaklyRegular R[X] (rs.map (C : R →+* R[X])) := by
  constructor
  intro i hi
  have hi' : i < rs.length := by simpa only [List.length_map] using hi
  have hprev := hrs.regular_mod_prev i hi'
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at hprev ⊢
  have hI : Ideal.ofList ((rs.map (C : R →+* R[X])).take i) =
      (Ideal.ofList (rs.take i)).map (C : R →+* R[X]) := by
    rw [← List.map_take, Ideal.map_ofList]
  rw [hI]
  simpa only [List.getElem_map] using
    constant_regular_mod_extended_ideal (Ideal.ofList (rs.take i)) rs[i] hprev

theorem weaklyRegular_map_C_append_monic {R : Type*} [CommRing R]
    (rs : List R) (hrs : RingTheory.Sequence.IsWeaklyRegular R rs)
    (a : R) (h : ℕ) (hh : h ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular R[X]
      (rs.map (C : R →+* R[X]) ++ [X ^ h - C a]) := by
  rw [RingTheory.Sequence.isWeaklyRegular_append_iff]
  refine ⟨weaklyRegular_map_C rs hrs, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff,
    Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList]
  exact monic_regular_mod_extended_ideal (Ideal.ofList rs) a h hh

/-- A new positive-degree monic equation also keeps the full ideal proper.
The target used to witness properness is an actual adjoined-root ring over
the previous quotient, whose nontriviality is proved from monicity. -/
theorem regular_map_C_append_monic {R : Type*} [CommRing R]
    (rs : List R) (hrs : RingTheory.Sequence.IsRegular R rs)
    (a : R) (h : ℕ) (hh : h ≠ 0) :
    RingTheory.Sequence.IsRegular R[X]
      (rs.map (C : R →+* R[X]) ++ [X ^ h - C a]) := by
  let I := Ideal.ofList rs
  have hproper : I ≠ ⊤ := by
    intro hi
    apply hrs.top_ne_smul
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact hi.symm
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hproper
  let f : (R ⧸ I)[X] := X ^ h - C ((Ideal.Quotient.mk I) a)
  have hf : f.Monic := monic_X_pow_sub_C _ hh
  have hfunit : ¬ IsUnit f := by
    intro hunit
    have heq := hf.eq_one_of_isUnit hunit
    have hd := congrArg natDegree heq
    have hh0 : h = 0 := by simpa only [f, natDegree_X_pow_sub_C, natDegree_one] using hd
    exact hh hh0
  have : Nontrivial (AdjoinRoot f) := by
    change Nontrivial ((R ⧸ I)[X] ⧸ Ideal.span {f})
    exact Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hfunit)
  let ψ : R[X] →+* AdjoinRoot f :=
    (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Ideal.Quotient.mk I))
  apply regular_of_weaklyRegular_in_kernel _
    (weaklyRegular_map_C_append_monic rs hrs.toIsWeaklyRegular a h hh) ψ
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hrI : r ∈ I := Ideal.subset_span hr
    have hr0 : (Ideal.Quotient.mk I) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrI
    simp only [ψ, RingHom.comp_apply, coe_mapRingHom, map_C, hr0, map_zero]
  · have hp' : p = X ^ h - C a := by simpa only [List.mem_singleton] using hp
    subst p
    change (AdjoinRoot.mk f) ((X ^ h - C a).map (Ideal.Quotient.mk I)) = 0
    have hmap : (X ^ h - C a).map (Ideal.Quotient.mk I) = f := by
      simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [hmap]
    exact AdjoinRoot.mk_self

/-- Three triangular equations form an actual regular sequence over every
nonzero coefficient ring. Each right hand side is any polynomial in the
preceding variables; only the three new-variable exponents must be positive. -/
theorem triangular_three_regular {R : Type*} [CommRing R] [Nontrivial R]
    (a₁ : R) (a₂ : R[X]) (a₃ : R[X][X]) (h₁ h₂ h₃ : ℕ)
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hh₃ : h₃ ≠ 0) :
    RingTheory.Sequence.IsRegular (R := R[X][X][X]) R[X][X][X]
      [C (C (X ^ h₁ - C a₁)), C (X ^ h₂ - C a₂), X ^ h₃ - C a₃] := by
  have hs₁ : RingTheory.Sequence.IsRegular (R := R[X]) R[X] [X ^ h₁ - C a₁] := by
    simpa only [List.map_nil, List.nil_append] using
      regular_map_C_append_monic ([] : List R) (RingTheory.Sequence.IsRegular.nil R R)
        a₁ h₁ hh₁
  have hs₂ : RingTheory.Sequence.IsRegular (R := R[X][X]) R[X][X]
      [C (X ^ h₁ - C a₁), X ^ h₂ - C a₂] := by
    simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
      regular_map_C_append_monic [X ^ h₁ - C a₁] hs₁ a₂ h₂ hh₂
  simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
    regular_map_C_append_monic [C (X ^ h₁ - C a₁), X ^ h₂ - C a₂] hs₂ a₃ h₃ hh₃

section Coordinates

variable (K : Type*) [CommRing K]

noncomputable def twoDescendingEquiv : MvPolynomial (Fin 2) K ≃ₐ[K] K[X][X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))

noncomputable def threeDescendingEquiv : MvPolynomial (Fin 3) K ≃ₐ[K] K[X][X][X] :=
  (MvPolynomial.finSuccEquiv K 2).trans (Polynomial.mapAlgEquiv (twoDescendingEquiv K))

noncomputable def fourDescendingEquiv : MvPolynomial (Fin 4) K ≃ₐ[K] K[X][X][X][X] :=
  (MvPolynomial.finSuccEquiv K 3).trans (Polynomial.mapAlgEquiv (threeDescendingEquiv K))

theorem twoDescendingEquiv_X_zero :
    twoDescendingEquiv K (MvPolynomial.X 0) = (X : K[X][X]) := by
  simp only [twoDescendingEquiv, AlgEquiv.trans_apply,
    MvPolynomial.finSuccEquiv_X_zero, coe_mapAlgEquiv, map_X]

theorem twoDescendingEquiv_X_succ (j : Fin 1) :
    twoDescendingEquiv K (MvPolynomial.X j.succ) = (C X : K[X][X]) := by
  simp only [twoDescendingEquiv, AlgEquiv.trans_apply,
    MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv]

theorem threeDescendingEquiv_X_zero :
    threeDescendingEquiv K (MvPolynomial.X 0) = (X : K[X][X][X]) := by
  simp only [threeDescendingEquiv, AlgEquiv.trans_apply,
    MvPolynomial.finSuccEquiv_X_zero, coe_mapAlgEquiv, map_X]

theorem threeDescendingEquiv_X_succ (j : Fin 2) :
    threeDescendingEquiv K (MvPolynomial.X j.succ) =
      C (twoDescendingEquiv K (MvPolynomial.X j)) := by
  simp only [threeDescendingEquiv, AlgEquiv.trans_apply,
    MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  rfl

theorem fourDescendingEquiv_X_zero :
    fourDescendingEquiv K (MvPolynomial.X 0) = (X : K[X][X][X][X]) := by
  simp only [fourDescendingEquiv, AlgEquiv.trans_apply,
    MvPolynomial.finSuccEquiv_X_zero, coe_mapAlgEquiv, map_X]

theorem fourDescendingEquiv_X_succ (j : Fin 3) :
    fourDescendingEquiv K (MvPolynomial.X j.succ) =
      C (threeDescendingEquiv K (MvPolynomial.X j)) := by
  simp only [fourDescendingEquiv, AlgEquiv.trans_apply,
    MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  rfl

/-- Coordinates 0,1,2,3 are respectively the parameter and the three
successively adjoined variables. This is an explicit invertible map. -/
noncomputable def fourVariableEquiv :
    MvPolynomial (Fin 4) K ≃ₐ[K] K[X][X][X][X] :=
  (MvPolynomial.renameEquiv K Fin.revPerm).trans (fourDescendingEquiv K)

theorem fourVariableEquiv_X (i : Fin 4) :
    fourVariableEquiv K (MvPolynomial.X i) = fourDescendingEquiv K (MvPolynomial.X i.rev) := by
  simp only [fourVariableEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Fin.revPerm_apply]

@[simp] theorem fourVariableEquiv_X_zero :
    fourVariableEquiv K (MvPolynomial.X 0) = (C (C (C X)) : K[X][X][X][X]) := by
  rw [fourVariableEquiv_X]
  change fourDescendingEquiv K (MvPolynomial.X (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = _
  rw [fourDescendingEquiv_X_succ, threeDescendingEquiv_X_succ, twoDescendingEquiv_X_succ]

@[simp] theorem fourVariableEquiv_X_one :
    fourVariableEquiv K (MvPolynomial.X 1) = (C (C X) : K[X][X][X][X]) := by
  rw [fourVariableEquiv_X]
  change fourDescendingEquiv K (MvPolynomial.X (Fin.succ (Fin.succ (0 : Fin 2)))) = _
  rw [fourDescendingEquiv_X_succ, threeDescendingEquiv_X_succ, twoDescendingEquiv_X_zero]

@[simp] theorem fourVariableEquiv_X_two :
    fourVariableEquiv K (MvPolynomial.X 2) = (C X : K[X][X][X][X]) := by
  rw [fourVariableEquiv_X]
  change fourDescendingEquiv K (MvPolynomial.X (Fin.succ (0 : Fin 3))) = _
  rw [fourDescendingEquiv_X_succ, threeDescendingEquiv_X_zero]

@[simp] theorem fourVariableEquiv_X_three :
    fourVariableEquiv K (MvPolynomial.X 3) = (X : K[X][X][X][X]) := by
  rw [fourVariableEquiv_X]
  change fourDescendingEquiv K (MvPolynomial.X 0) = _
  exact fourDescendingEquiv_X_zero K

end Coordinates

/-- Parameter 0; relation 1 uses only parameter 0, relation 2 only 0 and 1,
and relation 3 only 0, 1 and 2. The six RHS exponents may also be zero. -/
noncomputable def triangularBinomials (K : Type*) [CommRing K]
    (h₁ h₂ h₃ p₀ q₀ q₁ r₀ r₁ r₂ : ℕ) : List (MvPolynomial (Fin 4) K) :=
  [MvPolynomial.X 1 ^ h₁ - MvPolynomial.X 0 ^ p₀,
    MvPolynomial.X 2 ^ h₂ - MvPolynomial.X 0 ^ q₀ * MvPolynomial.X 1 ^ q₁,
    MvPolynomial.X 3 ^ h₃ -
      MvPolynomial.X 0 ^ r₀ * MvPolynomial.X 1 ^ r₁ * MvPolynomial.X 2 ^ r₂]

set_option backward.isDefEq.respectTransparency false in
/-- The displayed three actual four-variable binomials are a genuine
regular sequence. No ideal-generation or kernel-equality hypothesis occurs. -/
theorem triangular_binomials_regular (K : Type*) [CommRing K] [Nontrivial K]
    (h₁ h₂ h₃ p₀ q₀ q₁ r₀ r₁ r₂ : ℕ)
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hh₃ : h₃ ≠ 0) :
    RingTheory.Sequence.IsRegular (R := MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K)
      (triangularBinomials K h₁ h₂ h₃ p₀ q₀ q₁ r₀ r₁ r₂) := by
  let _ : CommRing K[X][X][X][X] := by
    with_unfolding_all exact (Polynomial.commRing (R := K[X][X][X]))
  let e := fourVariableEquiv K
  let rs := triangularBinomials K h₁ h₂ h₃ p₀ q₀ q₁ r₀ r₁ r₂
  have hreg := triangular_three_regular (R := K[X]) (X ^ p₀)
    (C (X ^ q₀) * X ^ q₁) (C (C (X ^ r₀)) * C (X ^ r₁) * X ^ r₂)
    h₁ h₂ h₃ hh₁ hh₂ hh₃
  have hmap : RingTheory.Sequence.IsRegular (R := K[X][X][X][X]) K[X][X][X][X]
      (rs.map e) := by
    with_unfolding_all simpa only [rs, e, triangularBinomials, List.map_cons, List.map_nil,
      map_sub, map_pow, map_mul, fourVariableEquiv_X_zero, fourVariableEquiv_X_one,
      fourVariableEquiv_X_two, fourVariableEquiv_X_three] using hreg
  with_unfolding_all apply (e.toAddEquiv.isRegular_congr (as := rs) (bs := rs.map e) ?_).mpr hmap
  apply List.forall₂_map_right_iff.mpr
  apply List.forall₂_same.mpr
  intro f _ x
  exact e.map_mul f x

end E4.Classification.TriangularRegular
