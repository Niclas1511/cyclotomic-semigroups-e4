module

public import CyclotomicE4.BresinskyProof.E4.Classification.Critical
public import CyclotomicE4.BresinskyProof.Cyclotomic.Stretched.Apery

/-!
# Intrinsic undercritical boxes and unique actual Apéry factorizations

With a parameter coordinate omitted, disjoint remainders use at most three
variables. One remainder is therefore pure, and intrinsic critical
minimality gives weight injectivity. No kernel or Markov hypothesis occurs.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

/-- The actual finite positive-coordinate support of an exponent vector. -/
def positiveSupport (u : Fin 4 → ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun i => 0 < u i

@[simp] theorem mem_positiveSupport (u : Fin 4 → ℕ) (i : Fin 4) :
    i ∈ positiveSupport u ↔ 0 < u i := by simp [positiveSupport]

/-- A vector with at most one positive coordinate is a genuine pure vector. -/
theorem pure_of_positiveSupport_card_le_one (u : Fin 4 → ℕ)
    (hc : (positiveSupport u).card ≤ 1) :
    ∃ i, u = Pi.single i (u i) := by
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
  refine ⟨i, ?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · have huj : u j = 0 := by
      by_contra hne
      have hj : j ∈ positiveSupport u := by rw [mem_positiveSupport]; omega
      exact hji (Finset.mem_singleton.mp (hi hj))
    simp [Pi.single_eq_of_ne hji, huj]

/-- Two disjoint supports omitting the parameter use at most three indices. -/
theorem disjoint_support_card_sum_le_three (p : Fin 4) (u v : Fin 4 → ℕ)
    (hup : u p = 0) (hvp : v p = 0)
    (hdisj : ∀ i, u i = 0 ∨ v i = 0) :
    (positiveSupport u).card + (positiveSupport v).card ≤ 3 := by
  have hd : Disjoint (positiveSupport u) (positiveSupport v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (mem_positiveSupport u i).mp hi
    have hj' := (mem_positiveSupport v i).mp hj
    rcases hdisj i with h | h <;> omega
  have hsubset : positiveSupport u ∪ positiveSupport v ⊆
      (Finset.univ : Finset (Fin 4)).erase p := by
    intro i hi
    have hip : i ≠ p := by
      intro heq
      subst i
      rcases Finset.mem_union.mp hi with h | h
      · have hp := (mem_positiveSupport u p).mp h
        omega
      · have hp := (mem_positiveSupport v p).mp h
        omega
    simp [hip]
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hd] at hc
  simpa using hc

/-- The finite three-variable pigeonhole step: one of two disjoint vectors
must be pure. There is no bounded search over numerical exponents. -/
theorem disjoint_three_variables_has_pure_side (p : Fin 4) (u v : Fin 4 → ℕ)
    (hup : u p = 0) (hvp : v p = 0)
    (hdisj : ∀ i, u i = 0 ∨ v i = 0) :
    (∃ i, u = Pi.single i (u i)) ∨ (∃ i, v = Pi.single i (v i)) := by
  have hc := disjoint_support_card_sum_le_three p u v hup hvp hdisj
  have hor : (positiveSupport u).card ≤ 1 ∨ (positiveSupport v).card ≤ 1 := by omega
  rcases hor with hu | hv
  · exact Or.inl (pure_of_positiveSupport_card_le_one u hu)
  · exact Or.inr (pure_of_positiveSupport_card_le_one v hv)

/-- The common monomial factor of two actual exponent vectors. -/
def commonCoordinates (u v : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun i => min (u i) (v i)

theorem common_add_left_remainder (u v : Fin 4 → ℕ) :
    commonCoordinates u v + (u - commonCoordinates u v) = u := by
  funext i
  change min (u i) (v i) + (u i - min (u i) (v i)) = u i
  omega

theorem common_add_right_remainder (u v : Fin 4 → ℕ) :
    commonCoordinates u v + (v - commonCoordinates u v) = v := by
  funext i
  change min (u i) (v i) + (v i - min (u i) (v i)) = v i
  omega

theorem disjoint_remainders (u v : Fin 4 → ℕ) :
    ∀ i, (u - commonCoordinates u v) i = 0 ∨
      (v - commonCoordinates u v) i = 0 := by
  intro i
  change u i - min (u i) (v i) = 0 ∨ v i - min (u i) (v i) = 0
  omega

theorem equal_weight_remainders (n u v : Fin 4 → ℕ)
    (hw : weight n u = weight n v) :
    weight n (u - commonCoordinates u v) =
      weight n (v - commonCoordinates u v) := by
  have hl := congrArg (weight n) (common_add_left_remainder u v)
  have hr := congrArg (weight n) (common_add_right_remainder u v)
  rw [weight_add] at hl hr
  omega

/-- Intrinsic weight injectivity on the undercritical three-variable box. -/
theorem undercritical_box_weight_injective (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (p : Fin 4) (u v : Fin 4 → ℕ)
    (hup : u p = 0) (hvp : v p = 0)
    (hu : ∀ i, u i < criticalExponent n i)
    (hv : ∀ i, v i < criticalExponent n i)
    (hw : weight n u = weight n v) : u = v := by
  let c := commonCoordinates u v
  let u' := u - c
  let v' := v - c
  have hup' : u' p = 0 := by simp [u', c, commonCoordinates, hup]
  have hvp' : v' p = 0 := by simp [v', c, commonCoordinates, hvp]
  have hu' (i : Fin 4) : u' i < criticalExponent n i :=
    lt_of_le_of_lt (Nat.sub_le _ _) (hu i)
  have hv' (i : Fin 4) : v' i < criticalExponent n i :=
    lt_of_le_of_lt (Nat.sub_le _ _) (hv i)
  have hw' : weight n u' = weight n v' := equal_weight_remainders n u v hw
  have hdisj : ∀ i, u' i = 0 ∨ v' i = 0 := disjoint_remainders u v
  have heq : u' = v' := by
    rcases disjoint_three_variables_has_pure_side p u' v' hup' hvp' hdisj with h | h
    · obtain ⟨i, hi⟩ := h
      have hwi : weight n u' = u' i * n i :=
        (congrArg (weight n) hi).trans (weight_single n i (u' i))
      have hvpure := pure_factorization_unique n hn (hw'.symm.trans hwi) (hu' i)
      exact hi.trans hvpure.symm
    · obtain ⟨i, hi⟩ := h
      have hwi : weight n v' = v' i * n i :=
        (congrArg (weight n) hi).trans (weight_single n i (v' i))
      have hupure := pure_factorization_unique n hn (hw'.trans hwi) (hv' i)
      exact hupure.trans hi.symm
  calc
    u = c + u' := (common_add_left_remainder u v).symm
    _ = c + v' := congrArg (fun r => c + r) heq
    _ = v := common_add_right_remainder u v

/-- A critical representative for every nonparameter variable can be chosen
to use the parameter. Existence is enough; a distinguished choice is unnecessary. -/
def CriticalParameterCover (n : Fin 4 → ℕ) (p : Fin 4) : Prop :=
  ∀ i, i ≠ p → ∃ w : Fin 4 → ℕ,
    w i = 0 ∧ weight n w = criticalExponent n i * n i ∧ 0 < w p

theorem criticalParameterCover_of_selected (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (p : Fin 4)
    (h : ∀ i, i ≠ p → 0 < criticalWitness n hn i p) :
    CriticalParameterCover n p := by
  intro i hip
  exact ⟨criticalWitness n hn i, criticalWitness_self n hn i,
    criticalWitness_weight n hn i, h i hip⟩

/-- A factorization of an actual Apéry element cannot use the parameter. -/
theorem apery_factorization_parameter_zero (n : Fin 4 → ℕ)
    (_hn : ∀ i, 0 < n i) (p : Fin 4) {d : ℕ}
    (hd : AperyMembership n (n p) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) : u p = 0 := by
  by_contra hne
  have hup : 1 ≤ u p := by omega
  let r := u - Pi.single p 1
  have heq : Pi.single p 1 + r = u := single_add_sub_eq u p 1 hup
  have hw := congrArg (weight n) heq
  rw [weight_add, weight_single, one_mul, hu] at hw
  apply hd.2
  refine ⟨by omega, r, ?_⟩
  omega

/-- Critical replacement by a parameter-using witness bounds every exponent
in every actual Apéry factorization, before any symmetry hypothesis. -/
theorem apery_factorization_undercritical (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (p : Fin 4) (hcover : CriticalParameterCover n p)
    {d : ℕ} (hd : AperyMembership n (n p) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) : ∀ i, u i < criticalExponent n i := by
  have hup := apery_factorization_parameter_zero n hn p hd hu
  intro i
  by_cases hip : i = p
  · subst i
    rw [hup]
    exact criticalExponent_pos n hn p
  · by_contra hnot
    have hci : criticalExponent n i ≤ u i := by omega
    obtain ⟨w, _hwi, hww, hwp⟩ := hcover i hip
    let r := u - Pi.single i (criticalExponent n i)
    have heq : Pi.single i (criticalExponent n i) + r = u :=
      single_add_sub_eq u i _ hci
    have hw := congrArg (weight n) heq
    rw [weight_add, weight_single, hu] at hw
    have hreplace : weight n (r + w) = d := by rw [weight_add, hww]; omega
    have hpzero := apery_factorization_parameter_zero n hn p hd hreplace
    have hpos : 0 < (r + w) p := by change 0 < r p + w p; omega
    omega

/-- Consequently every actual Apéry element has one complete factorization
fiber, not merely a singleton component in some chosen move graph. -/
theorem apery_factorization_unique (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (p : Fin 4) (hcover : CriticalParameterCover n p)
    {d : ℕ} (hd : AperyMembership n (n p) d) {u v : Fin 4 → ℕ}
    (hu : weight n u = d) (hv : weight n v = d) : u = v := by
  exact undercritical_box_weight_injective n hn p u v
    (apery_factorization_parameter_zero n hn p hd hu)
    (apery_factorization_parameter_zero n hn p hd hv)
    (apery_factorization_undercritical n hn p hcover hd hu)
    (apery_factorization_undercritical n hn p hcover hd hv)
    (hu.trans hv.symm)

theorem apery_factorizations_eq_singleton (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (p : Fin 4) (hcover : CriticalParameterCover n p)
    {d : ℕ} (hd : AperyMembership n (n p) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) : factorizations n d = {u} := by
  ext v
  rw [mem_factorizations n hn, Finset.mem_singleton]
  exact ⟨fun hv => apery_factorization_unique n hn p hcover hd hv hu,
    fun hv => by simpa only [hv] using hu⟩

theorem apery_factorizations_card_one (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (p : Fin 4) (hcover : CriticalParameterCover n p)
    {d : ℕ} (hd : AperyMembership n (n p) d) : (factorizations n d).card = 1 := by
  obtain ⟨u, hu⟩ := hd.1
  rw [apery_factorizations_eq_singleton n hn p hcover hd hu]
  simp

/-- Every subcritical pure power of a nonparameter variable is genuinely in
Apéry: removing the parameter would give a second pure-weight factorization. -/
theorem subcritical_pure_mem_apery (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (p i : Fin 4) (hip : i ≠ p) (k : ℕ) (hk : k < criticalExponent n i) :
    AperyMembership n (n p) (k * n i) := by
  refine ⟨generated_mul_generator n i k, ?_⟩
  rintro ⟨hle, v, hv⟩
  have hweight : weight n (v + Pi.single p 1) = k * n i := by
    rw [weight_add, weight_single, one_mul, hv]
    omega
  have hsingle := pure_factorization_unique n hn hweight hk
  have hp := congrFun hsingle p
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hip.symm] at hp
  omega

end E4.Classification
