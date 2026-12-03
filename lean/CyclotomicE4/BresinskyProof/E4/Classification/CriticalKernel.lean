module

public import CyclotomicE4.BresinskyProof.E4.Classification.Critical
public import CyclotomicE4.BresinskyProof.E4.Classification.BinomialKernel

/-!
# Finite reduction of a four-variable toric kernel

The coefficients are the actual intrinsic critical exponents. Chosen critical
witnesses are genuine nonnegative factorizations. The remaining generators
are actual disjoint two-against-two relations with all coordinates strictly
below those coefficients.
-/

@[expose] public section

namespace E4.Classification.CriticalKernel

open Cyclotomic NightResearch.MarkovConnectivity
open scoped BigOperators Classical

abbrev Vector := Fin 4 → ℕ

def positiveSupport (u : Vector) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => 0 < u i)

@[simp] theorem mem_positiveSupport (u : Vector) (i : Fin 4) :
    i ∈ positiveSupport u ↔ 0 < u i := by simp [positiveSupport]

def TwoPositive (u : Vector) : Prop := 2 ≤ (positiveSupport u).card

def DisjointSupport (u v : Vector) : Prop := ∀ i, u i = 0 ∨ v i = 0

def CommonCoordinate (u v : Vector) : Prop := ∃ i, 0 < u i ∧ 0 < v i

theorem disjointSupport_of_not_common {u v : Vector} (h : ¬ CommonCoordinate u v) :
    DisjointSupport u v := by
  intro i
  by_cases hui : u i = 0
  · exact Or.inl hui
  · exact Or.inr (by by_contra hvi; exact h ⟨i, by omega, by omega⟩)

theorem disjointSupport_symm {u v : Vector} (h : DisjointSupport u v) :
    DisjointSupport v u := fun i => (h i).symm

theorem support_disjoint {u v : Vector} (h : DisjointSupport u v) :
    Disjoint (positiveSupport u) (positiveSupport v) := by
  apply Finset.disjoint_left.mpr
  intro i hui hvi
  have hp := (mem_positiveSupport u i).mp hui
  have hq := (mem_positiveSupport v i).mp hvi
  rcases h i with hi | hi <;> omega

theorem support_card_eq_two_of_disjoint {u v : Vector}
    (hu : TwoPositive u) (hv : TwoPositive v) (hd : DisjointSupport u v) :
    (positiveSupport u).card = 2 ∧ (positiveSupport v).card = 2 := by
  have hc := Finset.card_le_card (Finset.subset_univ (positiveSupport u ∪ positiveSupport v))
  rw [Finset.card_union_of_disjoint (support_disjoint hd)] at hc
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  change 2 ≤ (positiveSupport u).card at hu
  change 2 ≤ (positiveSupport v).card at hv
  omega

theorem twoPositive_ne_zero {u : Vector} (hu : TwoPositive u) : u ≠ 0 := by
  rintro rfl
  simp [TwoPositive, positiveSupport] at hu

theorem pure_or_twoPositive (u : Vector) (hu : u ≠ 0) :
    (∃ i, 0 < u i ∧ u = Pi.single i (u i)) ∨ TwoPositive u := by
  by_cases ht : TwoPositive u
  · exact Or.inr ht
  · left
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    have hcard : (positiveSupport u).card ≤ 1 := by
      unfold TwoPositive at ht
      omega
    refine ⟨i, by omega, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j; simp
    · have hz : u j = 0 := by
        by_contra hj
        have heq := Finset.card_le_one.mp hcard j
          ((mem_positiveSupport u j).mpr (by omega)) i
          ((mem_positiveSupport u i).mpr (by omega))
        exact hji heq
      simp [Pi.single_eq_of_ne hji, hz]

theorem twoPositive_add_right {u : Vector} (hu : TwoPositive u) (v : Vector) :
    TwoPositive (u + v) := by
  apply hu.trans (Finset.card_le_card ?_)
  intro i hi
  simp only [mem_positiveSupport, Pi.add_apply] at hi ⊢
  omega

/-- In four variables a two-coordinate witness omitting i must intersect
any other two-coordinate vector omitting i. -/
theorem common_of_twoPositive_omit {r v : Vector} {i : Fin 4}
    (hr : TwoPositive r) (hv : TwoPositive v) (hri : r i = 0) (hvi : v i = 0) :
    CommonCoordinate r v := by
  by_contra hcommon
  have hd := support_disjoint (disjointSupport_of_not_common hcommon)
  have hsub : positiveSupport r ∪ positiveSupport v ⊆ Finset.univ.erase i := by
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ j⟩
    intro hji
    subst j
    rcases Finset.mem_union.mp hj with hj | hj
    · have hp := (mem_positiveSupport r i).mp hj
      omega
    · have hp := (mem_positiveSupport v i).mp hj
      omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hc
  simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin] at hc
  unfold TwoPositive at hr hv
  omega

def Bounded (n : Vector) (u : Vector) : Prop := ∀ i, u i < criticalExponent n i

def IsBoundedPair (n : Vector) (uv : Vector × Vector) : Prop :=
  weight n uv.1 = weight n uv.2 ∧ DisjointSupport uv.1 uv.2 ∧
    TwoPositive uv.1 ∧ TwoPositive uv.2 ∧ Bounded n uv.1 ∧ Bounded n uv.2

abbrev BoundedPair (n : Vector) := {uv : Vector × Vector // IsBoundedPair n uv}

theorem boundedPair_support_cards (n : Vector) (p : BoundedPair n) :
    (positiveSupport p.val.1).card = 2 ∧ (positiveSupport p.val.2).card = 2 :=
  support_card_eq_two_of_disjoint p.property.2.2.1 p.property.2.2.2.1 p.property.2.1

noncomputable instance boundedPair_finite (n : Vector) : Finite (BoundedPair n) := by
  let f : BoundedPair n → ((i : Fin 4) → Fin (criticalExponent n i)) ×
      ((i : Fin 4) → Fin (criticalExponent n i)) := fun p =>
    (fun i => ⟨p.val.1 i, p.property.2.2.2.2.1 i⟩,
      fun i => ⟨p.val.2 i, p.property.2.2.2.2.2 i⟩)
  apply Finite.of_injective f
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact congrArg (fun z => (z.1 i).val) hpq
  · funext i
    exact congrArg (fun z => (z.2 i).val) hpq

abbrev GeneratorIndex (n : Vector) := Fin 4 ⊕ BoundedPair n

/-- Four critical pairs plus every genuinely bounded disjoint mixed pair. -/
noncomputable def endpoints (n : Vector) (r : Fin 4 → Vector) :
    GeneratorIndex n → Bool → Vector
  | .inl i, false => Pi.single i (criticalExponent n i)
  | .inl i, true => r i
  | .inr p, false => p.val.1
  | .inr p, true => p.val.2

abbrev Reach (n : Vector) (r : Fin 4 → Vector) :=
  Relation.ReflTransGen (TranslatedMove (endpoints n r))

theorem endpoints_homogeneous (n : Vector) (r : Fin 4 → Vector)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (j : GeneratorIndex n) :
    weight n (endpoints n r j false) = weight n (endpoints n r j true) := by
  cases j with
  | inl i => simpa only [endpoints, weight_single] using (hrw i).symm
  | inr p => exact p.property.1

theorem translatedMove_preserves_weight {J : Type*} (E : J → Bool → Vector)
    (n : Vector) (he : ∀ j, weight n (E j false) = weight n (E j true))
    {u v : Vector} (h : TranslatedMove E u v) : weight n u = weight n v := by
  obtain ⟨j, s, w, rfl, rfl⟩ := h
  rw [weight_add, weight_add]
  cases s with
  | false => exact congrArg (fun a => a + weight n w) (he j)
  | true => exact congrArg (fun a => a + weight n w) (he j).symm

theorem critical_step (n : Vector) (r : Fin 4 → Vector) (u : Vector) (i : Fin 4)
    (hi : criticalExponent n i ≤ u i) :
    TranslatedMove (endpoints n r) u
      (r i + (u - Pi.single i (criticalExponent n i))) := by
  exact ⟨.inl i, false, u - Pi.single i (criticalExponent n i),
    (single_add_sub_eq u i _ hi).symm, rfl⟩

/-- A common variable reduces the weight strictly, and paths in that lower
fiber lift by adding back the common variable. -/
theorem reachable_of_commonCoordinate (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) {d : ℕ}
    (ih : ∀ x y, weight n x < d → weight n x = weight n y → Reach n r x y)
    {u v : Vector} (hu : weight n u = d) (hw : weight n u = weight n v)
    (hc : CommonCoordinate u v) : Reach n r u v := by
  obtain ⟨i, hui, hvi⟩ := hc
  let e : Vector := Pi.single i 1
  let x : Vector := u - e
  let y : Vector := v - e
  have hx : e + x = u := single_add_sub_eq u i 1 (by omega)
  have hy : e + y = v := single_add_sub_eq v i 1 (by omega)
  have hxw : n i + weight n x = d := by
    have h := congrArg (weight n) hx
    simpa only [e, weight_add, weight_single, one_mul, hu] using h
  have hyw : n i + weight n y = d := by
    have h := congrArg (weight n) hy
    simpa only [e, weight_add, weight_single, one_mul, ← hw, hu] using h
  have hxy := ih x y (by have := hn i; omega) (by omega)
  have hpath := reachable_add_right (endpoints n r) hxy e
  have hx' : x + e = u := by simpa only [add_comm] using hx
  have hy' : y + e = v := by simpa only [add_comm] using hy
  simpa only [hx', hy'] using hpath

/-- Replacing a pure side produces at least two positive coordinates.
The replacement is allowed because the opposite disjoint factorization
witnesses an actual critical multiple. -/
theorem reach_twoPositive (n : Vector) (r : Fin 4 → Vector)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i))
    {u v : Vector} (hu : u ≠ 0) (hw : weight n u = weight n v)
    (hd : DisjointSupport u v) :
    ∃ u', Reach n r u u' ∧ weight n u' = weight n u ∧ TwoPositive u' := by
  rcases pure_or_twoPositive u hu with ⟨i, hui, hpure⟩ | ht
  · have hvi : v i = 0 := by rcases hd i with hi | hi; omega; exact hi
    have hc : criticalExponent n i ≤ u i := by
      apply criticalExponent_le
      refine ⟨hui, v, hvi, ?_⟩
      rw [← hw, hpure, weight_single]
      simp
    let u' := r i + (u - Pi.single i (criticalExponent n i))
    have hs := critical_step n r u i hc
    refine ⟨u', .single hs, ?_, twoPositive_add_right (hrt i) _⟩
    exact (translatedMove_preserves_weight (endpoints n r) n
      (endpoints_homogeneous n r hrw) hs).symm
  · exact ⟨u, .refl, rfl, ht⟩

theorem bounded_pair_reachable (n : Vector) (r : Fin 4 → Vector) {u v : Vector}
    (hw : weight n u = weight n v) (hd : DisjointSupport u v)
    (hu : TwoPositive u) (hv : TwoPositive v) (hbu : Bounded n u) (hbv : Bounded n v) :
    Reach n r u v := by
  let p : BoundedPair n := ⟨(u, v), hw, hd, hu, hv, hbu, hbv⟩
  exact .single ⟨.inr p, false, 0, by simp [endpoints, p], by simp [endpoints, p]⟩

theorem reachable_of_large_coordinate (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) (hrself : ∀ i, r i i = 0)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i)) {d : ℕ}
    (ih : ∀ x y, weight n x < d → weight n x = weight n y → Reach n r x y)
    {u v : Vector} (hu : weight n u = d) (hw : weight n u = weight n v)
    (hd : DisjointSupport u v) (hv : TwoPositive v)
    (i : Fin 4) (hi : criticalExponent n i ≤ u i) : Reach n r u v := by
  have hui : 0 < u i := (criticalExponent_pos n hn i).trans_le hi
  have hvi : v i = 0 := by rcases hd i with hi | hi; omega; exact hi
  obtain ⟨j, hrj, hvj⟩ := common_of_twoPositive_omit (hrt i) hv (hrself i) hvi
  let u' := r i + (u - Pi.single i (criticalExponent n i))
  have hs := critical_step n r u i hi
  have hw' : weight n u' = weight n u :=
    (translatedMove_preserves_weight (endpoints n r) n
      (endpoints_homogeneous n r hrw) hs).symm
  have hcommon : CommonCoordinate u' v := by
    refine ⟨j, ?_, hvj⟩
    change 0 < r i j + (u j - (Pi.single i (criticalExponent n i) : Vector) j)
    omega
  exact .head hs (reachable_of_commonCoordinate n r hn ih (hw'.trans hu)
    (hw'.trans hw) hcommon)

theorem reachable_of_disjoint_twoPositive (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) (hrself : ∀ i, r i i = 0)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i)) {d : ℕ}
    (ih : ∀ x y, weight n x < d → weight n x = weight n y → Reach n r x y)
    {u v : Vector} (hu : weight n u = d) (hw : weight n u = weight n v)
    (hd : DisjointSupport u v) (htu : TwoPositive u) (htv : TwoPositive v) :
    Reach n r u v := by
  by_cases hbu : Bounded n u
  · by_cases hbv : Bounded n v
    · exact bounded_pair_reachable n r hw hd htu htv hbu hbv
    · change ¬ ∀ i, v i < criticalExponent n i at hbv
      obtain ⟨i, hi⟩ := not_forall.mp hbv
      exact reachable_symm (endpoints n r)
        (reachable_of_large_coordinate n r hn hrself hrw hrt ih
          (hw.symm.trans hu) hw.symm (disjointSupport_symm hd) htu i (by omega))
  · change ¬ ∀ i, u i < criticalExponent n i at hbu
    obtain ⟨i, hi⟩ := not_forall.mp hbu
    exact reachable_of_large_coordinate n r hn hrself hrw hrt ih hu hw hd htv i (by omega)

/-- Every genuine numerical fiber is connected by the four critical moves
and the finitely many bounded disjoint two-against-two moves. This is proved
by strong induction on the actual numerical weight. No presentation or
connectivity assumption is included among the hypotheses. -/
theorem fibers_connected (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) (hrself : ∀ i, r i i = 0)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i)) :
    ∀ u v, weight n u = weight n v → Reach n r u v := by
  suffices h : ∀ d u v, weight n u = d → weight n u = weight n v → Reach n r u v by
    intro u v hw
    exact h (weight n u) u v rfl hw
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro u v hu hw
      have hsmall : ∀ x y, weight n x < d → weight n x = weight n y → Reach n r x y := by
        intro x y hx hxy
        exact ih (weight n x) hx x y rfl hxy
      by_cases hc : CommonCoordinate u v
      · exact reachable_of_commonCoordinate n r hn hsmall hu hw hc
      have hd := disjointSupport_of_not_common hc
      by_cases hd0 : d = 0
      · have huz : u = 0 := (weight_eq_zero_iff n hn u).mp (hu.trans hd0)
        have hvz : v = 0 := (weight_eq_zero_iff n hn v).mp (hw.symm.trans (hu.trans hd0))
        subst u
        subst v
        exact .refl
      have hune : u ≠ 0 := by
        intro hz
        have hwz : weight n u = 0 := by rw [hz, weight_zero]
        omega
      have hvne : v ≠ 0 := by
        intro hz
        have hwz : weight n v = 0 := by rw [hz, weight_zero]
        omega
      obtain ⟨u', hup, huw, hut⟩ := reach_twoPositive n r hrw hrt hune hw hd
      by_cases hc' : CommonCoordinate u' v
      · exact hup.trans (reachable_of_commonCoordinate n r hn hsmall
          (huw.trans hu) (huw.trans hw) hc')
      have hd' := disjointSupport_of_not_common hc'
      obtain ⟨v', hvp, hvw, hvt⟩ := reach_twoPositive n r hrw hrt hvne
        (hw.symm.trans huw.symm) (disjointSupport_symm hd')
      have hw' : weight n u' = weight n v' := huw.trans (hw.trans hvw.symm)
      have hmid : Reach n r u' v' := by
        by_cases hc'' : CommonCoordinate u' v'
        · exact reachable_of_commonCoordinate n r hn hsmall (huw.trans hu) hw' hc''
        · exact reachable_of_disjoint_twoPositive n r hn hrself hrw hrt hsmall
            (huw.trans hu) hw' (disjointSupport_of_not_common hc'') hut hvt
      exact hup.trans (hmid.trans (reachable_symm (endpoints n r) hvp))

noncomputable def monomialEndpoints (n : Vector) (r : Fin 4 → Vector) :
    GeneratorIndex n → Bool → Exponent :=
  fun j s => exponentVector (endpoints n r j s)

theorem vectorMove_to_exponentMove (n : Vector) (r : Fin 4 → Vector)
    {u v : Vector} (h : TranslatedMove (endpoints n r) u v) :
    TranslatedMove (monomialEndpoints n r) (exponentVector u) (exponentVector v) := by
  obtain ⟨j, s, w, hu, hv⟩ := h
  refine ⟨j, s, exponentVector w, ?_, ?_⟩
  · ext i
    exact congrFun hu i
  · ext i
    exact congrFun hv i

theorem vectorReach_to_exponentReach (n : Vector) (r : Fin 4 → Vector)
    {u v : Vector} (h : Reach n r u v) :
    Relation.ReflTransGen (TranslatedMove (monomialEndpoints n r))
      (exponentVector u) (exponentVector v) := by
  apply Relation.ReflTransGen.lift exponentVector ?_ h
  intro p q hpq
  exact vectorMove_to_exponentMove n r hpq

variable (K : Type*) [CommRing K]

/-- The explicitly specified actual multivariate binomial generators. -/
noncomputable def criticalBoundedBinomial (n : Vector) (r : Fin 4 → Vector)
    (j : GeneratorIndex n) : MvPolynomial (Fin 4) K :=
  MvPolynomial.monomial (monomialEndpoints n r j false) 1 -
    MvPolynomial.monomial (monomialEndpoints n r j true) 1

noncomputable def criticalBoundedIdeal (n : Vector) (r : Fin 4 → Vector) :
    Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span (Set.range (criticalBoundedBinomial K n r))

theorem finite_generator_set (n : Vector) (r : Fin 4 → Vector) :
    (Set.range (criticalBoundedBinomial K n r)).Finite := Set.finite_range _

theorem criticalBoundedIdeal_eq_endpointIdeal (n : Vector) (r : Fin 4 → Vector) :
    criticalBoundedIdeal K n r = endpointIdeal K (monomialEndpoints n r) := rfl

/-- The entire actual polynomial kernel is generated by four intrinsic
critical binomials and the finite bounded disjoint two-against-two list. -/
theorem monomial_kernel_eq_criticalBoundedIdeal (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) (hrself : ∀ i, r i i = 0)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i)) :
    RingHom.ker (monomialParametrization K n) = criticalBoundedIdeal K n r := by
  rw [criticalBoundedIdeal_eq_endpointIdeal]
  apply BinomialKernel.monomial_kernel_eq_endpointIdeal_of_connected
  · intro j
    change weight n (exponentVector (endpoints n r j false)) =
      weight n (exponentVector (endpoints n r j true))
    simpa only [weight, exponentVector_apply] using endpoints_homogeneous n r hrw j
  · intro u v huv
    have hvec : weight n (u : Vector) = weight n (v : Vector) := huv
    have hpath := vectorReach_to_exponentReach n r (fibers_connected n r hn hrself hrw hrt u v hvec)
    simpa only [BinomialKernel.exponentVector_coe] using hpath

theorem polynomial_kernel_eq_criticalBoundedIdeal (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) (hrself : ∀ i, r i i = 0)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i)) :
    RingHom.ker (polynomialParametrization K n) = criticalBoundedIdeal K n r := by
  rw [polynomialParametrization_ker]
  exact monomial_kernel_eq_criticalBoundedIdeal K n r hn hrself hrw hrt

theorem torus_kernel_eq_criticalBoundedIdeal (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) (hrself : ∀ i, r i i = 0)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i)) :
    RingHom.ker (torusParametrization K n) = criticalBoundedIdeal K n r := by
  rw [torusParametrization_ker]
  exact polynomial_kernel_eq_criticalBoundedIdeal K n r hn hrself hrw hrt

/-- To show that a proposed ideal contains the whole actual toric kernel,
it suffices to check the four critical binomials and the finite bounded list. -/
theorem torus_kernel_le_of_finite_checks (n : Vector) (r : Fin 4 → Vector)
    (hn : ∀ i, 0 < n i) (hrself : ∀ i, r i i = 0)
    (hrw : ∀ i, weight n (r i) = criticalExponent n i * n i)
    (hrt : ∀ i, TwoPositive (r i)) (I : Ideal (MvPolynomial (Fin 4) K))
    (hcritical : ∀ i, criticalBoundedBinomial K n r (.inl i) ∈ I)
    (hbounded : ∀ p, criticalBoundedBinomial K n r (.inr p) ∈ I) :
    RingHom.ker (torusParametrization K n) ≤ I := by
  rw [torus_kernel_eq_criticalBoundedIdeal K n r hn hrself hrw hrt]
  apply Ideal.span_le.mpr
  rintro p ⟨j, rfl⟩
  cases j with
  | inl i => exact hcritical i
  | inr q => exact hbounded q

end E4.Classification.CriticalKernel
