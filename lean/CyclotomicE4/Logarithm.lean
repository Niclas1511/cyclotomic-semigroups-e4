import CyclotomicE4.FactorizationSupport
import CyclotomicE4.Fibers
import CyclotomicE4.LogSupport

/-! The support of the formal logarithm and the six moments of Section 2.4. -/
namespace CyclotomicE4

open scoped Pointwise
noncomputable section

/-- The power-sum consequences in Lemma 2.16. -/
theorem logPowerSum_support (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hgen : Generates M n) {m : ℕ} (hm : 0 < m) :
    (m ∉ multipleFactorizations n → logPowerSum (hilbertNumerator M n) m = 0) ∧
    (m ∉ multipleFactorizations n + multipleFactorizations n →
      logPowerSum (hilbertNumerator M n) m = -(m : ℂ) * (hilbertNumerator M n).coeff m) := by
  have h := formalLog_support M n hn hgen m
  constructor
  · intro hu
    simp [logPowerSum, hm.ne', h.1 hu]
  · intro hu
    simp [logPowerSum, hm.ne', h.2 hu, Polynomial.coeff_sub, Polynomial.coeff_one]

namespace BresinskyData

/-- Proposition 2.17: the ideal of multiply factorizable degrees is
the union of translates of the semigroup by the five relation degrees. -/
theorem multipleFactorizations_eq (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) :
    multipleFactorizations p.n =
      {m | ∃ i : Fin 5, ∃ x ∈ M.toAddSubmonoid, m = p.degree i + x} := by
  ext m
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    change weightedDegree p.n u = m at hu
    change weightedDegree p.n v = m at hv
    have hpath := hm (hu.trans hv.symm)
    cases hpath with
    | refl => exact (huv rfl).elim
    | tail _ hed =>
      obtain ⟨i, w, hed⟩ := hed
      refine ⟨i, weightedDegree p.n w, (hgen _).2 ⟨w, rfl⟩, ?_⟩
      rcases hed with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [weightedDegree_add, ← p.homogeneous i] at hv
        exact hv.symm.trans (Nat.add_comm _ _)
      · rw [weightedDegree_add] at hv
        exact hv.symm.trans (Nat.add_comm _ _)
  · rintro ⟨i, x, hx, rfl⟩
    obtain ⟨w, hw⟩ := (hgen _).1 hx
    change weightedDegree p.n w = x at hw
    refine ⟨w + p.left i, ?_, w + p.right i, ?_, fun h => p.left_ne_right i (add_left_cancel h)⟩
    · change weightedDegree p.n (w + p.left i) = _
      rw [weightedDegree_add, hw, Nat.add_comm]
      rfl
    · change weightedDegree p.n (w + p.right i) = _
      rw [weightedDegree_add, ← p.homogeneous i, hw, Nat.add_comm]
      rfl

private theorem degree_mem_multipleFactorizations (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) (i : Fin 5) :
    p.degree i ∈ multipleFactorizations p.n := by
  rw [p.multipleFactorizations_eq M hgen hm]
  exact ⟨i, 0, M.toAddSubmonoid.zero_mem, (Nat.add_zero _).symm⟩

/-- Corollary 2.18: the sum of the ideal with itself. -/
theorem multipleFactorizations_add_eq (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) :
    multipleFactorizations p.n + multipleFactorizations p.n =
      {m | ∃ i : Fin 5, ∃ x ∈ multipleFactorizations p.n, m = p.degree i + x} := by
  ext m
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp h
    rw [p.multipleFactorizations_eq M hgen hm] at hu
    obtain ⟨i, x, hx, rfl⟩ := hu
    have huv := multipleFactorizations_add_of_fiber_nonempty p.n hv ((hgen x).1 hx)
    exact ⟨i, v + x, huv, by ac_rfl⟩
  · rintro ⟨i, x, hx, rfl⟩
    exact Set.add_mem_add (p.degree_mem_multipleFactorizations M hgen hm i) hx

/-- Lemma 2.19: the six selected degrees avoid (U+U). -/
theorem selectedDegree_not_mem_multiple_add (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) (i : Fin 6) :
    p.selectedDegree i ∉ multipleFactorizations p.n + multipleFactorizations p.n := by
  rw [p.multipleFactorizations_add_eq M hgen hm]
  rintro ⟨j, x, hx, he⟩
  have hxpos := multipleFactorizations_pos p.n p.n_pos hx
  have hj : p.selectedDegree j.castSucc < p.selectedDegree i := by
    simp only [selectedDegree, Fin.lastCases_castSucc] at *
    omega
  have hs := p.positive_difference_subsingleton hm hj
  have hd : p.selectedDegree i - p.selectedDegree j.castSucc = x := by
    simp only [selectedDegree, Fin.lastCases_castSucc] at *
    omega
  rw [hd] at hs
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  exact huv (hs hu hv)

private def exponentSupport (u : Fin 4 → ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun i => 0 < u i

private theorem exponentSupport_nonempty (n u : Fin 4 → ℕ)
    (h : 0 < weightedDegree n u) : (exponentSupport u).Nonempty := by
  by_contra hs
  have hu : u = 0 := by
    funext i
    by_contra! hi
    have himem : i ∈ exponentSupport u := by simpa [exponentSupport] using Nat.pos_of_ne_zero hi
    exact hs ⟨i, himem⟩
  simp [hu, weightedDegree] at h

private theorem relation_faces (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) (i : Fin 5) :
    squarefreeFaces M p.n (p.degree i) =
      (exponentSupport (p.left i)).powerset ∪ (exponentSupport (p.right i)).powerset := by
  ext F
  simp only [mem_squarefreeFaces_iff M p.n hgen, p.relation_fiber hm i, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_union, Finset.mem_powerset, Finset.subset_iff,
    exponentSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl | rfl, hu⟩
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (h | h)
    · exact ⟨p.left i, Or.inl rfl, h⟩
    · exact ⟨p.right i, Or.inr rfl, h⟩

private theorem coeff_relation (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) (i : Fin 5) :
    (hilbertNumerator M p.n).coeff (p.degree i) = -1 := by
  rw [coeff_hilbertNumerator_eq_faceSum M p.n (p.n_pos 0), p.relation_faces M hgen hm i]
  let S := exponentSupport (p.left i)
  let T := exponentSupport (p.right i)
  have hpos : 0 < p.degree i :=
    multipleFactorizations_pos p.n p.n_pos (p.degree_mem_multipleFactorizations M hgen hm i)
  have hS : S.Nonempty := exponentSupport_nonempty p.n _ hpos
  have hT : T.Nonempty := exponentSupport_nonempty p.n _ (p.homogeneous i ▸ hpos)
  have hinter : S.powerset ∩ T.powerset = ({∅} : Finset (Finset (Fin 4))) := by
    ext F
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hSF, hTF⟩
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      have hs : 0 < p.left i k := by simpa [S, exponentSupport] using hSF hk
      have ht : 0 < p.right i k := by simpa [T, exponentSupport] using hTF hk
      rcases p.left_right_disjoint i k with h | h
      · exact hs.ne' h
      · exact ht.ne' h
    · rintro rfl
      simp
  have hs := Finset.sum_powerset_neg_one_pow_card_of_nonempty hS
  have ht := Finset.sum_powerset_neg_one_pow_card_of_nonempty hT
  have hsum := Finset.sum_union_inter (s₁ := S.powerset) (s₂ := T.powerset)
    (f := fun F => (-1 : ℤ) ^ F.card)
  rw [hinter, hs, ht] at hsum
  have hsum' : ∑ F ∈ S.powerset ∪ T.powerset, (-1 : ℤ) ^ F.card = -1 := by
    simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, add_zero] at hsum
    omega
  exact_mod_cast hsum'

private def cycleSupport (i : Fin 4) : Finset (Fin 4) :=
  (![({0, 3} : Finset (Fin 4)), {0, 1}, {1, 2}, {2, 3}] : Fin 4 → Finset (Fin 4)) i

private theorem exponentSupport_cycleMonomial (p : BresinskyData) (i : Fin 4) :
    exponentSupport (p.cycleMonomial i) = cycleSupport i := by
  have hab (k : Fin 4) : 0 < p.a k + p.b k := Nat.add_pos_left (p.a_pos k) _
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [exponentSupport, cycleSupport, cycleMonomial, hab, p.b_pos]

private def cycleFaces : Finset (Finset (Fin 4)) :=
  ((cycleSupport 0).powerset ∪ (cycleSupport 1).powerset) ∪
    ((cycleSupport 2).powerset ∪ (cycleSupport 3).powerset)

private def cycleVertices : Finset (Finset (Fin 4)) :=
  Finset.univ.image fun i => {i}

private def cycleEdges : Finset (Finset (Fin 4)) :=
  Finset.univ.image cycleSupport

/-- The empty face, four vertex faces and four edge faces give the alternating
face sum of the square from the cycle fiber. -/
private theorem cycleFaces_euler_sum :
    ∑ F ∈ cycleFaces, (-1 : ℤ) ^ F.card = 1 - 4 + 4 := by
  have hfaces : cycleFaces = {∅} ∪ cycleVertices ∪ cycleEdges := by decide
  have hvertdisj : Disjoint ({∅} : Finset (Finset (Fin 4))) cycleVertices := by decide
  have hedgedisj : Disjoint ({∅} ∪ cycleVertices) cycleEdges := by decide
  have hvert : ∑ F ∈ cycleVertices, (-1 : ℤ) ^ F.card = -4 := by
    have hcard : cycleVertices.card = 4 := by decide
    calc
      ∑ F ∈ cycleVertices, (-1 : ℤ) ^ F.card = ∑ _F ∈ cycleVertices, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro F hF
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
        simp
      _ = -4 := by norm_num [Finset.sum_const, hcard]
  have hedge : ∑ F ∈ cycleEdges, (-1 : ℤ) ^ F.card = 4 := by
    have hcard : cycleEdges.card = 4 := by decide
    calc
      ∑ F ∈ cycleEdges, (-1 : ℤ) ^ F.card = ∑ _F ∈ cycleEdges, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro F hF
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hF
        fin_cases i <;> decide
      _ = 4 := by norm_num [Finset.sum_const, hcard]
  rw [hfaces, Finset.sum_union hedgedisj, Finset.sum_union hvertdisj, hvert, hedge]
  simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, sub_eq_add_neg]

private theorem squarefreeFaces_cycle (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) :
    squarefreeFaces M p.n p.cycleDegree = cycleFaces := by
  ext F
  have hsupport (i : Fin 4) :
      (∀ k ∈ F, 0 < p.cycleMonomial i k) ↔ F ∈ (cycleSupport i).powerset := by
    rw [Finset.mem_powerset, ← p.exponentSupport_cycleMonomial i]
    simp [Finset.subset_iff, exponentSupport]
  simp only [mem_squarefreeFaces_iff M p.n hgen, p.cycle_fiber hm, Set.mem_range,
    cycleFaces, Finset.mem_union]
  constructor
  · rintro ⟨u, ⟨i, rfl⟩, hu⟩
    have hi := (hsupport i).1 hu
    fin_cases i <;> tauto
  · rintro ((h | h) | (h | h))
    · exact ⟨p.cycleMonomial 0, ⟨0, rfl⟩, (hsupport 0).2 h⟩
    · exact ⟨p.cycleMonomial 1, ⟨1, rfl⟩, (hsupport 1).2 h⟩
    · exact ⟨p.cycleMonomial 2, ⟨2, rfl⟩, (hsupport 2).2 h⟩
    · exact ⟨p.cycleMonomial 3, ⟨3, rfl⟩, (hsupport 3).2 h⟩

private theorem coeff_cycle (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) :
    (hilbertNumerator M p.n).coeff p.cycleDegree = 1 := by
  rw [coeff_hilbertNumerator_eq_faceSum M p.n (p.n_pos 0), p.squarefreeFaces_cycle M hgen hm]
  have hsum : ∑ F ∈ cycleFaces, (-1 : ℤ) ^ F.card = 1 := by
    norm_num [cycleFaces_euler_sum]
  exact_mod_cast hsum

/-- Lemma 2.20: the five positive moments, the negative cycle moment,
and the zero off-diagonal moments. -/
theorem selectedDegree_moments (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) :
    (∀ i : Fin 5, logPowerSum (hilbertNumerator M p.n) (p.degree i) = (p.degree i : ℂ)) ∧
    logPowerSum (hilbertNumerator M p.n) p.cycleDegree = -(p.cycleDegree : ℂ) ∧
    (∀ i j : Fin 6, i ≠ j →
      logPowerSum (hilbertNumerator M p.n)
        (max (p.selectedDegree i) (p.selectedDegree j) -
         min (p.selectedDegree i) (p.selectedDegree j)) = 0) := by
  have hdegreePos (i : Fin 5) : 0 < p.degree i :=
    multipleFactorizations_pos p.n p.n_pos (p.degree_mem_multipleFactorizations M hgen hm i)
  have hcyclePos : 0 < p.cycleDegree :=
    (hdegreePos (Fin.castSucc 0)).trans (p.cycle_difference_unique hm 0).1
  have hdiff (i j : Fin 6) (h : p.selectedDegree j < p.selectedDegree i) :
      logPowerSum (hilbertNumerator M p.n) (p.selectedDegree i - p.selectedDegree j) = 0 := by
    apply (logPowerSum_support M p.n p.n_pos hgen (Nat.sub_pos_of_lt h)).1
    rintro ⟨u, hu, v, hv, huv⟩
    exact huv (p.positive_difference_subsingleton hm h hu hv)
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · have hu := p.selectedDegree_not_mem_multiple_add M hgen hm i.castSucc
    simp only [selectedDegree, Fin.lastCases_castSucc] at hu
    rw [(logPowerSum_support M p.n p.n_pos hgen (hdegreePos i)).2 hu, p.coeff_relation M hgen hm i]
    ring
  · have hu := p.selectedDegree_not_mem_multiple_add M hgen hm (Fin.last 5)
    simp only [selectedDegree, Fin.lastCases_last] at hu
    rw [(logPowerSum_support M p.n p.n_pos hgen hcyclePos).2 hu, p.coeff_cycle M hgen hm, mul_one]
  · rcases lt_or_gt_of_ne (fun he => hij (p.selectedDegree_injective hm he)) with h | h
    · simpa only [max_eq_right h.le, min_eq_left h.le] using hdiff j i h
    · simpa only [max_eq_left h.le, min_eq_right h.le] using hdiff i j h

end BresinskyData
end
end CyclotomicE4
