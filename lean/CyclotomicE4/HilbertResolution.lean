import CyclotomicE4.Resolution
import CyclotomicE4.Numerator

/-! The Hilbert-series Euler characteristic of the explicit shifted resolution. -/

namespace CyclotomicE4

open Polynomial Finset
open scoped Classical

noncomputable section

/-- The scalar Hilbert series of a polynomial generator of weight (a). -/
private def weightSeries (a : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (fun m => if a ∣ m then 1 else 0)

private theorem weightSeries_mul_one_sub (a : ℕ) (ha : 0 < a) :
    weightSeries a * (1 - PowerSeries.X ^ a) = 1 := by
  ext m
  simp only [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', weightSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases h : a ≤ m
  · have hm : m ≠ 0 := by omega
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [ha.ne']
    · simp [h, Nat.dvd_sub_self_right, hlt.not_ge, hm]
  · rcases eq_or_ne m 0 with rfl | hm
    · simp [ha.ne']
    · have hd : ¬a ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      simp [h, hd, hm]

/-- The Hilbert series of the weighted polynomial ring. -/
private def freeSeries (n : Fin 4 → ℕ) : PowerSeries ℂ :=
  ∏ i, weightSeries (n i)

private theorem freeSeries_mul_denominator (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) :
    freeSeries n * (∏ i : Fin 4, (1 - PowerSeries.X ^ n i)) = 1 := by
  rw [freeSeries, ← Finset.prod_mul_distrib]
  simp [weightSeries_mul_one_sub, hn]

private theorem freeSeries_coeff_eq_card (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (m : ℕ) :
    PowerSeries.coeff m (freeSeries n) =
      (Nat.card {u : Fin 4 → ℕ // weightedDegree n u = m} : ℂ) := by
  classical
  let all := finsuppAntidiag (univ : Finset (Fin 4)) m
  let good := all.filter (fun l => ∀ i, n i ∣ l i)
  have hterm (l : Fin 4 →₀ ℕ) :
      (∏ i : Fin 4, PowerSeries.coeff (l i) (weightSeries (n i))) =
        if ∀ i, n i ∣ l i then 1 else 0 := by
    by_cases h : ∀ i, n i ∣ l i
    · simp [weightSeries, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      have hzero : PowerSeries.coeff (l i) (weightSeries (n i)) = 0 := by
        simp [weightSeries, hi]
      rw [Finset.prod_eq_zero (mem_univ i) hzero, if_neg h]
  have hcoef : PowerSeries.coeff m (freeSeries n) = (good.card : ℂ) := by
    rw [freeSeries, PowerSeries.coeff_prod]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    simp [good, all]
  let coordinates : {u : Fin 4 → ℕ // weightedDegree n u = m} ≃ ↥good := {
    toFun := fun u => ⟨Finsupp.equivFunOnFinite.symm (fun i => u.val i * n i), by
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · exact mem_finsuppAntidiag.mpr ⟨u.prop, Finset.subset_univ _⟩
      · intro i
        change n i ∣ u.val i * n i
        exact dvd_mul_left _ _⟩
    invFun := fun l => ⟨fun i => l.val i / n i, by
      obtain ⟨hpart, hdvd⟩ := Finset.mem_filter.mp l.prop
      unfold weightedDegree
      simp_rw [Nat.div_mul_cancel (hdvd _)]
      exact (mem_finsuppAntidiag.mp hpart).1⟩
    left_inv := fun u => by
      apply Subtype.ext
      funext i
      change u.val i * n i / n i = u.val i
      exact Nat.mul_div_cancel _ (hn i)
    right_inv := fun l => by
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp l.prop
      apply Subtype.ext
      ext i
      change l.val i / n i * n i = l.val i
      exact Nat.div_mul_cancel (hdvd i)
  }
  have hcard : Nat.card {u : Fin 4 → ℕ // weightedDegree n u = m} = good.card := by
    rw [Nat.card_congr coordinates, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcoef, hcard]

private abbrev Ring4 := MvPolynomial (Fin 4) ℂ

private def degreeSet (n : Fin 4 → ℕ) (s m : ℕ) : Set (Fin 4 →₀ ℕ) :=
  {u | Finsupp.weight n u + s = m}

/-- The degree m part of the shifted weighted polynomial ring R(-s). -/
private def grade (n : Fin 4 → ℕ) (s m : ℕ) : Submodule ℂ Ring4 :=
  Finsupp.supported ℂ ℂ (degreeSet n s m)

private def gradeProjection (n : Fin 4 → ℕ) (s m : ℕ) : Ring4 →ₗ[ℂ] grade n s m := by
  classical
  exact Finsupp.restrictDom ℂ ℂ (degreeSet n s m)

private theorem gradeProjection_fixed (n : Fin 4 → ℕ) (s m : ℕ) (v : grade n s m) :
    gradeProjection n s m v.val = v := by
  classical
  exact DFunLike.congr_fun (Finsupp.restrictDom_comp_subtype (M := ℂ) (R := ℂ) (degreeSet n s m)) v

private theorem gradeProjection_homogeneous (n : Fin 4 → ℕ) (s m d : ℕ) {f : Ring4}
    (hf : f.IsWeightedHomogeneous n d) :
    (gradeProjection n s m f : Ring4) = if d + s = m then f else 0 := by
  classical
  apply MvPolynomial.ext
  intro a
  change (if a ∈ degreeSet n s m then f.coeff a else 0) = _
  by_cases h : d + s = m
  · rw [if_pos h]
    by_cases ha : f.coeff a = 0
    · simp [ha]
    · rw [if_pos (show a ∈ degreeSet n s m from by
        change Finsupp.weight n a + s = m
        simpa only [hf ha] using h)]
  · rw [if_neg h, MvPolynomial.coeff_zero]
    by_cases ha : f.coeff a = 0
    · simp [ha]
    · rw [if_neg (show a ∉ degreeSet n s m from fun ha' => by
        change Finsupp.weight n a + s = m at ha'
        exact h (by simpa only [hf ha] using ha'))]

private theorem gradeProjection_mul (n : Fin 4 → ℕ) (s t m d : ℕ) {f : Ring4}
    (hf : f.IsWeightedHomogeneous n d) (hst : s + d = t) (g : Ring4) :
    (gradeProjection n s m (f*g) : Ring4) = f * (gradeProjection n t m g : Ring4) := by
  classical
  let ps := (grade n s m).subtype.comp (gradeProjection n s m)
  let pt := (grade n t m).subtype.comp (gradeProjection n t m)
  let mul := LinearMap.mulLeft ℂ f
  have heq : ps.comp mul = mul.comp pt := by
    apply MvPolynomial.linearMap_ext
    intro a
    apply LinearMap.ext_ring
    change (gradeProjection n s m (f * MvPolynomial.monomial a 1) : Ring4) =
      f * (gradeProjection n t m (MvPolynomial.monomial a 1) : Ring4)
    have hmon : (MvPolynomial.monomial a (1 : ℂ)).IsWeightedHomogeneous n (Finsupp.weight n a) :=
      MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl
    rw [gradeProjection_homogeneous _ _ _ _ (hf.mul hmon), gradeProjection_homogeneous _ _ _ _ hmon]
    have ha : d + Finsupp.weight n a + s = m ↔ Finsupp.weight n a + t = m := by omega
    by_cases h : Finsupp.weight n a + t = m <;> simp [ha, h]
  exact DFunLike.congr_fun heq g

private theorem finite_degreeSet (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (s m : ℕ) :
    (degreeSet n s m).Finite :=
  (Finsupp.finite_of_nat_weight_le n (fun i => (hn i).ne') m).subset fun _ h =>
    Nat.le_trans (Nat.le_add_right _ _) h.le

private theorem grade_finite (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (s m : ℕ) :
    FiniteDimensional ℂ (grade n s m) := by
  classical
  letI : Fintype (degreeSet n s m) := (finite_degreeSet n hn s m).fintype
  exact Module.Finite.of_injective
    (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) (degreeSet n s m)).toLinearMap
    (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) (degreeSet n s m)).injective

private theorem finrank_grade (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (s m : ℕ) :
    (Module.finrank ℂ (grade n s m) : ℂ) =
      PowerSeries.coeff m (freeSeries n * PowerSeries.X ^ s) := by
  classical
  letI : Fintype (degreeSet n s m) := (finite_degreeSet n hn s m).fintype
  have hf :
      Module.finrank ℂ (grade n s m) = Nat.card (degreeSet n s m) := by
    calc
      _ = Module.finrank ℂ ((degreeSet n s m) →₀ ℂ) :=
        (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) (degreeSet n s m)).finrank_eq
      _ = Fintype.card (degreeSet n s m) := Module.finrank_finsupp_self _
      _ = _ := Nat.card_eq_fintype_card.symm
  rw [hf, PowerSeries.coeff_mul_X_pow']
  by_cases hs : s ≤ m
  · rw [if_pos hs, freeSeries_coeff_eq_card n hn]
    congr 1
    apply Nat.card_congr
    refine Finsupp.equivFunOnFinite.subtypeEquiv (fun a => ?_)
    have ha : Finsupp.weight n a = weightedDegree n (Finsupp.equivFunOnFinite a) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [weightedDegree]
      · simp
    change Finsupp.weight n a + s = m ↔ weightedDegree n (Finsupp.equivFunOnFinite a) = m - s
    rw [← ha]
    omega
  · rw [if_neg hs]
    haveI : IsEmpty (degreeSet n s m) := ⟨fun a => hs (a.prop ▸ Nat.le_add_left _ _)⟩
    simp [Nat.card_eq_fintype_card]

private def ambientProjection (n : Fin 4 → ℕ) (s m : ℕ) : Ring4 →ₗ[ℂ] Ring4 :=
  (grade n s m).subtype.comp (gradeProjection n s m)

private abbrev gradedVectors (n : Fin 4 → ℕ) (s : Fin 5 → ℕ) (m : ℕ) :=
  ∀ i, grade n (s i) m

private def gradedVectors_inclusion (n : Fin 4 → ℕ) (s : Fin 5 → ℕ) (m : ℕ) :
    gradedVectors n s m →ₗ[ℂ] (Fin 5 → Ring4) where
  toFun v i := (v i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def gradedVectors_projection (n : Fin 4 → ℕ) (s : Fin 5 → ℕ) (m : ℕ) :
    (Fin 5 → Ring4) →ₗ[ℂ] gradedVectors n s m where
  toFun v i := gradeProjection n (s i) m (v i)
  map_add' u v := funext (fun i => map_add (gradeProjection n (s i) m) (u i) (v i))
  map_smul' c v := funext (fun i => map_smul (gradeProjection n (s i) m) c (v i))

private theorem gradedVectors_projection_fixed (n : Fin 4 → ℕ) (s : Fin 5 → ℕ) (m : ℕ)
    (v : gradedVectors n s m) :
    gradedVectors_projection n s m (gradedVectors_inclusion n s m v) = v :=
  funext (fun i => gradeProjection_fixed n (s i) m (v i))

private theorem projection_first (p : BresinskyData) (hres : p.IsExplicitMinimalResolution ℂ)
    (m : ℕ) (v : Fin 5 → Ring4) :
    (gradeProjection p.n 0 m (p.firstDifferential ℂ v) : Ring4) =
      p.firstDifferential ℂ
        (gradedVectors_inclusion p.n p.degree m (gradedVectors_projection p.n p.degree m v)) := by
  change ambientProjection p.n 0 m (∑ i, v i * p.resolutionBinomial ℂ i) =
    ∑ i, (gradeProjection p.n (p.degree i) m (v i) : Ring4) * p.resolutionBinomial ℂ i
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [ambientProjection, LinearMap.comp_apply, Submodule.subtype_apply, mul_comm] using
    gradeProjection_mul p.n 0 (p.degree i) m (p.degree i)
      (hres.homogeneous_binomials i) (zero_add _) (v i)

private theorem projection_second (p : BresinskyData) (hres : p.IsExplicitMinimalResolution ℂ)
    (m : ℕ) (v : Fin 5 → Ring4) :
    gradedVectors_inclusion p.n p.degree m
      (gradedVectors_projection p.n p.degree m (p.secondDifferential ℂ v)) =
    p.secondDifferential ℂ
      (gradedVectors_inclusion p.n (fun i => p.resolutionTopDegree - p.degree i) m
        (gradedVectors_projection p.n (fun i => p.resolutionTopDegree - p.degree i) m v)) := by
  funext i
  change ambientProjection p.n (p.degree i) m (∑ j, p.resolutionMatrix ℂ i j * v j) =
    ∑ j, p.resolutionMatrix ℂ i j *
      (gradeProjection p.n (p.resolutionTopDegree - p.degree j) m (v j) : Ring4)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p.resolutionMatrix ℂ i j = 0
  · simp [h]
  · obtain ⟨d, hshift, hhom⟩ := hres.homogeneous_middle i j h
    exact gradeProjection_mul p.n (p.degree i) (p.resolutionTopDegree - p.degree j) m d
      hhom hshift (v j)

private theorem projection_third (p : BresinskyData) (hres : p.IsExplicitMinimalResolution ℂ)
    (m : ℕ) (v : Ring4) :
    gradedVectors_inclusion p.n (fun i => p.resolutionTopDegree - p.degree i) m
      (gradedVectors_projection p.n (fun i => p.resolutionTopDegree - p.degree i) m
        (p.thirdDifferential ℂ v)) =
    p.thirdDifferential ℂ (gradeProjection p.n p.resolutionTopDegree m v : Ring4) := by
  funext i
  change (gradeProjection p.n (p.resolutionTopDegree - p.degree i) m
    (v * p.resolutionBinomial ℂ i) : Ring4) =
      (gradeProjection p.n p.resolutionTopDegree m v : Ring4) * p.resolutionBinomial ℂ i
  simpa only [mul_comm] using gradeProjection_mul p.n (p.resolutionTopDegree - p.degree i)
    p.resolutionTopDegree m (p.degree i) (hres.homogeneous_binomials i)
    (Nat.sub_add_cancel (hres.positive_shifts i).2.le) v

/-- Exactness passes to a graded component because the differential commutes
with the projections onto the component. -/
private theorem exact_projected {A B C A' B' C' : Type*} [Zero C] [Zero C']
    (f : A → B) (g : B → C) (hf : Function.Exact f g)
    (ia : A' → A) (ib : B' → B) (ic : C' → C)
    (pa : A → A') (pb : B → B') (pc : C → C')
    (ha : Function.LeftInverse pa ia) (hb : Function.LeftInverse pb ib)
    (h0a : ∀ x, ib (pb (f x)) = f (ia (pa x)))
    (h0b : ∀ y, ic (pc (g y)) = g (ib (pb y)))
    (hc0 : ic 0 = 0) (hpc0 : pc 0 = 0) :
    Function.Exact (fun x => pb (f (ia x))) (fun y => pc (g (ib y))) := by
  intro y
  constructor
  · intro h
    change pc (g (ib y)) = 0 at h
    have hg : g (ib y) = 0 := by
      have hh := h0b (ib y)
      rw [hb, h, hc0] at hh
      exact hh.symm
    obtain ⟨x, hx⟩ := (hf (ib y)).mp hg
    refine ⟨pa x, ?_⟩
    change pb (f (ia (pa x))) = y
    rw [← h0a, hb, hx, hb]
  · rintro ⟨x, hx⟩
    have hfi := h0a (ia x)
    rw [ha] at hfi
    change pb (f (ia x)) = y at hx
    change pc (g (ib y)) = 0
    rw [← hx, hfi, hf.apply_apply_eq_zero, hpc0]

private theorem projection_presentation (p : BresinskyData) (m : ℕ) (f : Ring4) :
    Polynomial.monomial m ((p.resolutionPresentation ℂ f).coeff m) =
      p.resolutionPresentation ℂ (gradeProjection p.n 0 m f : Ring4) := by
  classical
  let phi := (p.resolutionPresentation ℂ).toLinearMap
  have heq : (Polynomial.monomial m).comp ((Polynomial.lcoeff ℂ m).comp phi) =
      phi.comp (ambientProjection p.n 0 m) := by
    apply MvPolynomial.linearMap_ext
    intro a
    apply LinearMap.ext_ring
    let u : Fin 4 → ℕ := Finsupp.equivFunOnFinite a
    have hu : BresinskyData.resolutionMonomial ℂ u = MvPolynomial.monomial a 1 := by
      simp [BresinskyData.resolutionMonomial, u]
    change Polynomial.monomial m ((p.resolutionPresentation ℂ (MvPolynomial.monomial a 1)).coeff m) =
      p.resolutionPresentation ℂ (gradeProjection p.n 0 m (MvPolynomial.monomial a 1) : Ring4)
    have hd : Finsupp.weight p.n a = weightedDegree p.n u := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [weightedDegree, u]
      · simp
    have hmon : (MvPolynomial.monomial a (1 : ℂ)).IsWeightedHomogeneous p.n (weightedDegree p.n u) :=
      MvPolynomial.isWeightedHomogeneous_monomial _ _ _ hd
    rw [gradeProjection_homogeneous _ _ _ _ hmon, ← hu, p.presentation_monomial ℂ]
    by_cases h : weightedDegree p.n u = m
    · simp [h, Polynomial.monomial_one_right_eq_X_pow, p.presentation_monomial ℂ]
    · simp [h, Ne.symm h, Polynomial.coeff_X_pow]
  exact DFunLike.congr_fun heq f

private theorem presentation_exact_first (p : BresinskyData) (hres : p.IsExplicitMinimalResolution ℂ) :
    Function.Exact (p.firstDifferential ℂ) (p.resolutionPresentation ℂ) := by
  intro x
  have hs : p.resolutionAugmentation ℂ x = 0 ↔ p.resolutionPresentation ℂ x = 0 := by
    rw [BresinskyData.resolutionAugmentation, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  exact hs.symm.trans (hres.exact_first x)

private def gradeAugmentation (p : BresinskyData) (m : ℕ) : grade p.n 0 m →ₗ[ℂ] ℂ :=
  (Polynomial.lcoeff ℂ m).comp ((p.resolutionPresentation ℂ).toLinearMap.comp (grade p.n 0 m).subtype)

private theorem gradeAugmentation_rank (M : NumericalSemigroup) (p : BresinskyData)
    (hgen : Generates M p.n) (m : ℕ) :
    (Module.finrank ℂ (gradeAugmentation p m).range : ℂ) =
      if m ∈ M.toAddSubmonoid then 1 else 0 := by
  classical
  by_cases h : m ∈ M.toAddSubmonoid
  · obtain ⟨u, hu⟩ := (hgen m).mp h
    change weightedDegree p.n u = m at hu
    let b := BresinskyData.resolutionMonomial ℂ u
    let v := gradeProjection p.n 0 m b
    have hv : v.val = b := by
      change (gradeProjection p.n 0 m b : Ring4) = b
      have hmon : b.IsWeightedHomogeneous p.n m := by
        apply MvPolynomial.isWeightedHomogeneous_monomial
        rw [Finsupp.weight_apply, Finsupp.sum_fintype]
        · simpa [weightedDegree] using hu
        · simp
      simp [gradeProjection_homogeneous _ _ _ _ hmon]
    have h1 : gradeAugmentation p m v = 1 := by
      change (p.resolutionPresentation ℂ v.val).coeff m = 1
      rw [hv, p.presentation_monomial ℂ, hu]
      simp
    have htop : (gradeAugmentation p m).range = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro c
      exact ⟨c • v, by rw [map_smul, h1, smul_eq_mul, mul_one]⟩
    rw [if_pos h]
    have hnat : Module.finrank ℂ (gradeAugmentation p m).range = 1 := by
      exact (congrArg (fun J : Submodule ℂ ℂ => Module.finrank ℂ J) htop).trans (by simp)
    exact_mod_cast hnat
  · have hz (v : grade p.n 0 m) : v.val = 0 := by
      apply MvPolynomial.ext
      intro a
      rw [MvPolynomial.coeff_zero]
      have hv := (Finsupp.mem_supported' ℂ (s := degreeSet p.n 0 m) v.val).mp v.prop
      apply hv
      intro ha
      apply h
      apply (hgen m).mpr
      refine ⟨Finsupp.equivFunOnFinite a, ?_⟩
      change weightedDegree p.n (Finsupp.equivFunOnFinite a) = m
      have he : Finsupp.weight p.n a = weightedDegree p.n (Finsupp.equivFunOnFinite a) := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype]
        · simp [weightedDegree]
        · simp
      change Finsupp.weight p.n a + 0 = m at ha
      omega
    have hn : gradeAugmentation p m = 0 := by
      ext v
      change (p.resolutionPresentation ℂ v.val).coeff m = 0
      simp [hz v]
    simp [hn, h]

private theorem grade_euler (M : NumericalSemigroup) (p : BresinskyData)
    (hgen : Generates M p.n) (hres : p.IsExplicitMinimalResolution ℂ) (m : ℕ) :
    (if m ∈ M.toAddSubmonoid then (1 : ℂ) else 0) =
      PowerSeries.coeff m (freeSeries p.n) -
      (∑ i : Fin 5, PowerSeries.coeff m (freeSeries p.n * PowerSeries.X ^ p.degree i)) +
      (∑ i : Fin 5, PowerSeries.coeff m
        (freeSeries p.n * PowerSeries.X ^ (p.resolutionTopDegree - p.degree i))) -
      PowerSeries.coeff m (freeSeries p.n * PowerSeries.X ^ p.resolutionTopDegree) := by
  classical
  let n := p.n
  let d1 := p.degree
  let d2 := fun i => p.resolutionTopDegree - p.degree i
  let D := p.resolutionTopDegree
  let i3 := (grade n D m).subtype
  let i2 := gradedVectors_inclusion n d2 m
  let i1 := gradedVectors_inclusion n d1 m
  let i0 := (grade n 0 m).subtype
  let p3 := gradeProjection n D m
  let p2 := gradedVectors_projection n d2 m
  let p1 := gradedVectors_projection n d1 m
  let p0 := gradeProjection n 0 m
  let g3 := p2.comp (((p.thirdDifferential ℂ).restrictScalars ℂ).comp i3)
  let g2 := p1.comp (((p.secondDifferential ℂ).restrictScalars ℂ).comp i2)
  let g1 := p0.comp (((p.firstDifferential ℂ).restrictScalars ℂ).comp i1)
  let g0 := gradeAugmentation p m
  have exact21 : Function.Exact g2 g1 := by
    exact exact_projected _ _ hres.exact_second i2 i1 i0 p2 p1 p0
      (gradedVectors_projection_fixed n d2 m) (gradedVectors_projection_fixed n d1 m)
      (projection_second p hres m) (projection_first p hres m) (map_zero i0) (map_zero p0)
  have exact32 : Function.Exact g3 g2 := by
    exact exact_projected _ _ hres.exact_third i3 i2 i1 p3 p2 p1
      (gradeProjection_fixed n D m) (gradedVectors_projection_fixed n d2 m)
      (projection_third p hres m) (projection_second p hres m) (map_zero i1) (map_zero p1)
  have exact10 : Function.Exact g1 g0 := by
    exact exact_projected _ _ (presentation_exact_first p hres) i1 i0
      (Polynomial.monomial m) p1 p0 (Polynomial.lcoeff ℂ m) (gradedVectors_projection_fixed n d1 m)
      (gradeProjection_fixed n 0 m) (projection_first p hres m) (projection_presentation p m)
      (map_zero _) (map_zero _)
  have inj3 : Function.Injective g3 := by
    intro v w h
    apply Subtype.ext
    apply hres.injective_last
    have hh := congrArg (fun x => i2 x) h
    change i2 (p2 (p.thirdDifferential ℂ v.val)) =
      i2 (p2 (p.thirdDifferential ℂ w.val)) at hh
    rw [show i2 (p2 (p.thirdDifferential ℂ v.val)) =
        p.thirdDifferential ℂ (gradeProjection n D m v.val : Ring4) from
        projection_third p hres m v.val,
      show i2 (p2 (p.thirdDifferential ℂ w.val)) =
        p.thirdDifferential ℂ (gradeProjection n D m w.val : Ring4) from
        projection_third p hres m w.val, gradeProjection_fixed, gradeProjection_fixed] at hh
    exact hh
  letI : FiniteDimensional ℂ (grade n D m) := grade_finite n p.n_pos D m
  letI : FiniteDimensional ℂ (grade n 0 m) := grade_finite n p.n_pos 0 m
  letI : ∀ i : Fin 5, FiniteDimensional ℂ (grade n (d2 i) m) :=
    fun i => grade_finite n p.n_pos (d2 i) m
  letI : ∀ i : Fin 5, FiniteDimensional ℂ (grade n (d1 i) m) :=
    fun i => grade_finite n p.n_pos (d1 i) m
  have h0 := g0.finrank_range_add_finrank_ker
  have h1 := g1.finrank_range_add_finrank_ker
  have h2 := g2.finrank_range_add_finrank_ker
  have h3 := LinearMap.finrank_range_of_inj inj3
  rw [LinearMap.exact_iff.mp exact10] at h0
  rw [LinearMap.exact_iff.mp exact21] at h1
  rw [LinearMap.exact_iff.mp exact32, h3] at h2
  change Module.finrank ℂ g0.range + Module.finrank ℂ g1.range =
    Module.finrank ℂ (grade n 0 m) at h0
  have heuler :
      Module.finrank ℂ g0.range + Module.finrank ℂ (gradedVectors n d1 m) +
        Module.finrank ℂ (grade n D m) =
      Module.finrank ℂ (grade n 0 m) + Module.finrank ℂ (gradedVectors n d2 m) := by
    omega
  have hc :
      (Module.finrank ℂ g0.range : ℂ) + (Module.finrank ℂ (gradedVectors n d1 m) : ℂ) +
        (Module.finrank ℂ (grade n D m) : ℂ) =
      (Module.finrank ℂ (grade n 0 m) : ℂ) + (Module.finrank ℂ (gradedVectors n d2 m) : ℂ) := by
    exact_mod_cast heuler
  rw [show (Module.finrank ℂ g0.range : ℂ) = _ from gradeAugmentation_rank M p hgen m,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, Nat.cast_sum, Nat.cast_sum] at hc
  simp_rw [finrank_grade n p.n_pos] at hc
  simp only [pow_zero, mul_one] at hc
  change (if m ∈ M.toAddSubmonoid then (1 : ℂ) else 0) =
      PowerSeries.coeff m (freeSeries n) -
      (∑ i : Fin 5, PowerSeries.coeff m (freeSeries n * PowerSeries.X ^ d1 i)) +
      (∑ i : Fin 5, PowerSeries.coeff m (freeSeries n * PowerSeries.X ^ d2 i)) -
      PowerSeries.coeff m (freeSeries n * PowerSeries.X ^ D)
  linear_combination hc

/-- The degreewise Euler identity for the explicit exact graded sequence. -/
private theorem resolution_euler_series (M : NumericalSemigroup) (p : BresinskyData)
    (hgen : Generates M p.n) (hres : p.IsExplicitMinimalResolution ℂ) :
    hilbertSeries M =
      (resolutionNumerator p p.resolutionTopDegree : PowerSeries ℂ) * freeSeries p.n := by
  classical
  have hcast : (resolutionNumerator p p.resolutionTopDegree : PowerSeries ℂ) =
      1 - (∑ i : Fin 5, PowerSeries.X ^ p.degree i) +
        (∑ i : Fin 5, PowerSeries.X ^ (p.resolutionTopDegree - p.degree i)) -
        PowerSeries.X ^ p.resolutionTopDegree := by
    change Polynomial.coeToPowerSeries.ringHom (R := ℂ)
      (resolutionNumerator p p.resolutionTopDegree) = _
    simp only [resolutionNumerator, map_sub, map_add, map_one, map_sum, map_pow,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  ext m
  rw [hcast, mul_comm _ (freeSeries p.n), mul_sub, mul_add, mul_sub,
    Finset.mul_sum, Finset.mul_sum, mul_one]
  simp only [hilbertSeries, PowerSeries.coeff_mk, map_sub, map_add, map_sum]
  exact grade_euler M p hgen hres m

/-- The alternating Hilbert numerator obtained from the graded free resolution. -/
theorem bresinsky_hilbert_numerator (M : NumericalSemigroup) (p : BresinskyData)
    (hgen : Generates M p.n) (hres : p.IsExplicitMinimalResolution ℂ) :
    hilbertNumerator M p.n = resolutionNumerator p p.resolutionTopDegree := by
  apply Polynomial.coe_injective ℂ
  rw [hilbertNumerator_eq_series_mul, resolution_euler_series M p hgen hres, mul_assoc,
    freeSeries_mul_denominator p.n p.n_pos, mul_one]

end
end CyclotomicE4
