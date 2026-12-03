module

public import CyclotomicE4.BresinskyProof.E4.Classification.BoundedFibers
public import CyclotomicE4.BresinskyProof.E4.Classification.Symmetry
public import CyclotomicE4.BresinskyProof.E4.Classification.PurePairMembership

/-!
# Numerical rigidity in the three-plus-one branch

The key condition is preservation of the two actual critical coefficients
in a rectangular three-generator block. Symmetry of the enlarged actual
semigroup then forces the proposed additional generator into that block.
-/

@[expose] public section

namespace E4.Classification.PurePairSymmetry

open Cyclotomic Cyclotomic.Stretched
open scoped BigOperators Classical

abbrev Vector := Fin 4 → ℕ

/-- One genuine critical witness, using parameter zero. -/
def Covered (n : Vector) (i : Fin 4) : Prop :=
  ∃ w : Vector, w i = 0 ∧ weight n w = criticalExponent n i * n i ∧ 0 < w 0

/-- A single parameter-using critical witness bounds that coordinate of
every actual Apéry factorization. -/
theorem apery_coordinate_bounded (n : Vector) (hn : ∀ i, 0 < n i)
    (i : Fin 4) (hcover : Covered n i) {d : ℕ}
    (hd : AperyMembership n (n 0) d) {u : Vector} (hu : weight n u = d) :
    u i < criticalExponent n i := by
  by_contra hnot
  have hci : criticalExponent n i ≤ u i := by omega
  obtain ⟨w, _hwi, hww, hwp⟩ := hcover
  let r := u - Pi.single i (criticalExponent n i)
  have heq : Pi.single i (criticalExponent n i) + r = u := single_add_sub_eq u i _ hci
  have hw := congrArg (weight n) heq
  rw [weight_add, weight_single, hu] at hw
  have hreplace : weight n (r + w) = d := by rw [weight_add, hww]; omega
  have hz := apery_factorization_parameter_zero n hn 0 hd hreplace
  have hp : 0 < (r + w) 0 := by change 0 < r 0 + w 0; omega
  omega

/-- Crossing the two bounded coordinates would produce a pure relation
strictly below one of the actual critical coefficients. -/
theorem no_crossing_bounded_coordinates (n : Vector) (hn : ∀ i, 0 < n i)
    (u v : Vector) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu1 : u 1 < criticalExponent n 1) (hv2 : v 2 < criticalExponent n 2)
    (hw : weight n u = weight n v) (h1 : v 1 < u 1) (h2 : u 2 < v 2) : False := by
  let a := u - commonCoordinates u v
  let b := v - commonCoordinates u v
  have ha0 : a 0 = 0 := by simp [a, commonCoordinates, hu0]
  have hb0 : b 0 = 0 := by simp [b, commonCoordinates, hv0]
  have ha2 : a 2 = 0 := by
    change u 2 - min (u 2) (v 2) = 0
    omega
  have hb1 : b 1 = 0 := by
    change v 1 - min (u 1) (v 1) = 0
    omega
  have ha1 : 0 < a 1 := by
    change 0 < u 1 - min (u 1) (v 1)
    omega
  have hb2 : 0 < b 2 := by
    change 0 < v 2 - min (u 2) (v 2)
    omega
  have hw' : weight n a = weight n b := equal_weight_remainders n u v hw
  have hd := disjoint_remainders u v 3
  change a 3 = 0 ∨ b 3 = 0 at hd
  rcases hd with ha3 | hb3
  · have hapure : a = Pi.single 1 (a 1) := by
      funext i
      fin_cases i <;> simp [ha0, ha2, ha3]
    have haw : weight n a = a 1 * n 1 :=
      (congrArg (weight n) hapure).trans (weight_single n 1 (a 1))
    have habound : a 1 < criticalExponent n 1 := (Nat.sub_le _ _).trans_lt hu1
    have hbpure := pure_factorization_unique n hn (hw'.symm.trans haw) habound
    have hz := congrFun hbpure 2
    simp only [Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1)] at hz
    omega
  · have hbpure : b = Pi.single 2 (b 2) := by
      funext i
      fin_cases i <;> simp [hb0, hb1, hb3]
    have hbw : weight n b = b 2 * n 2 :=
      (congrArg (weight n) hbpure).trans (weight_single n 2 (b 2))
    have hbbound : b 2 < criticalExponent n 2 := (Nat.sub_le _ _).trans_lt hv2
    have hapure := pure_factorization_unique n hn (hw'.trans hbw) hbbound
    have hz := congrFun hapure 1
    simp only [Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2)] at hz
    omega

theorem bounded_projections_comparable (n : Vector) (hn : ∀ i, 0 < n i)
    (u v : Vector) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu1 : u 1 < criticalExponent n 1) (hv1 : v 1 < criticalExponent n 1)
    (hu2 : u 2 < criticalExponent n 2) (hv2 : v 2 < criticalExponent n 2)
    (hw : weight n u = weight n v) :
    (u 1 ≤ v 1 ∧ u 2 ≤ v 2) ∨ (v 1 ≤ u 1 ∧ v 2 ≤ u 2) := by
  by_cases h1 : u 1 ≤ v 1
  · by_cases h2 : u 2 ≤ v 2
    · exact Or.inl ⟨h1, h2⟩
    · by_cases h1' : v 1 ≤ u 1
      · exact Or.inr ⟨h1', by omega⟩
      · exact False.elim (no_crossing_bounded_coordinates n hn v u hv0 hu0 hv1 hu2
          hw.symm (by omega) (by omega))
  · by_cases h2 : v 2 ≤ u 2
    · exact Or.inr ⟨by omega, h2⟩
    · exact False.elim (no_crossing_bounded_coordinates n hn u v hu0 hv0 hu1 hv2
        hw (by omega) (by omega))

theorem top_factorization_max_coordinate (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (i : Fin 4) (hi : i ≠ 0)
    (hcover : Covered n i) :
    ∃ u : Vector, weight n u = actualFrobenius n hc + n 0 ∧
      u i = criticalExponent n i - 1 := by
  have hci := criticalExponent_pos n hn i
  have hk : criticalExponent n i - 1 < criticalExponent n i := by omega
  have hpure := subcritical_pure_mem_apery n hn 0 i hi _ hk
  have hm : Generated n (n 0) := by simpa using generated_mul_generator n 0 1
  have hcomp := standardSymmetric_implies_aperyComplements n hc hgap hsym (hn 0) hm
    ((criticalExponent n i - 1) * n i) hpure
  obtain ⟨w, hw⟩ := hcomp.1
  let u := Pi.single i (criticalExponent n i - 1) + w
  have hbound := apery_le_actualFrobenius_add n hc hpure
  have hu : weight n u = actualFrobenius n hc + n 0 := by
    dsimp only [u]
    rw [weight_add, weight_single, hw]
    omega
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 0)
  have hub := apery_coordinate_bounded n hn i hcover htop hu
  refine ⟨u, hu, ?_⟩
  have hcoord : u i = criticalExponent n i - 1 + w i := by simp [u]
  omega

/-- The two individually forced extreme coordinates occur together in one
actual top factorization. No uniqueness of the whole top fiber is assumed. -/
theorem top_factorization_corner (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (h₁ : Covered n 1) (h₂ : Covered n 2) :
    ∃ u : Vector, weight n u = actualFrobenius n hc + n 0 ∧
      u 1 = criticalExponent n 1 - 1 ∧ u 2 = criticalExponent n 2 - 1 := by
  obtain ⟨u, hu, hui⟩ := top_factorization_max_coordinate n hc hgap hn hsym 1 (by decide) h₁
  obtain ⟨v, hv, hvj⟩ := top_factorization_max_coordinate n hc hgap hn hsym 2 (by decide) h₂
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 0)
  have hu0 := apery_factorization_parameter_zero n hn 0 htop hu
  have hv0 := apery_factorization_parameter_zero n hn 0 htop hv
  have hu1 := apery_coordinate_bounded n hn 1 h₁ htop hu
  have hv1 := apery_coordinate_bounded n hn 1 h₁ htop hv
  have hu2 := apery_coordinate_bounded n hn 2 h₂ htop hu
  have hv2 := apery_coordinate_bounded n hn 2 h₂ htop hv
  rcases bounded_projections_comparable n hn u v hu0 hv0 hu1 hv1 hu2 hv2
    (hu.trans hv.symm) with h | h
  · refine ⟨v, hv, ?_, hvj⟩
    omega
  · refine ⟨u, hu, hui, ?_⟩
    omega

abbrev BoxIndex (n : Vector) := Fin (criticalExponent n 1) × Fin (criticalExponent n 2)

def boxVector (n : Vector) (i : BoxIndex n) : Vector := ![0, i.1.val, i.2.val, 0]

theorem boxVector_undercritical (n : Vector) (hn : ∀ i, 0 < n i) (j : BoxIndex n) :
    ∀ i, boxVector n j i < criticalExponent n i := by
  intro i
  fin_cases i
  · exact criticalExponent_pos n hn 0
  · exact j.1.isLt
  · exact j.2.isLt
  · exact criticalExponent_pos n hn 3

theorem box_weight_injective (n : Vector) (hn : ∀ i, 0 < n i) :
    Function.Injective (fun j : BoxIndex n => weight n (boxVector n j)) := by
  intro i j hij
  have heq := undercritical_box_weight_injective n hn 0 (boxVector n i) (boxVector n j)
    rfl rfl (boxVector_undercritical n hn i) (boxVector_undercritical n hn j) hij
  apply Prod.ext
  · apply Fin.ext
    exact congrFun heq 1
  · apply Fin.ext
    exact congrFun heq 2

theorem box_weight_mem_apery (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (h₁ : Covered n 1) (h₂ : Covered n 2)
    (i : BoxIndex n) : AperyMembership n (n 0) (weight n (boxVector n i)) := by
  obtain ⟨u, hu, hu1, hu2⟩ := top_factorization_corner n hc hgap hn hsym h₁ h₂
  have hle : boxVector n i ≤ u := by
    intro j
    fin_cases j
    · exact Nat.zero_le _
    · change i.1.val ≤ u 1
      have hi := i.1.isLt
      omega
    · change i.2.val ≤ u 2
      have hi := i.2.isLt
      omega
    · exact Nat.zero_le _
  let w := u - boxVector n i
  have hdecomp : boxVector n i + w = u := by
    funext j
    exact Nat.add_sub_of_le (hle j)
  have hw := congrArg (weight n) hdecomp
  rw [weight_add, hu] at hw
  exact apery_of_generated_semigroupLe n
    (actualFrobenius_add_mem_apery n hc hgap (hn 0)) ⟨boxVector n i, rfl⟩
    ⟨weight n w, ⟨w, rfl⟩, hw.symm⟩

/-- Every generated degree descends to the actual Apéry set by repeatedly
subtracting the positive parameter. This requires no cofiniteness. -/
theorem exists_apery_remainder (n : Vector) (m : ℕ) (hm : 0 < m) :
    ∀ d, Generated n d → ∃ a k, AperyMembership n m a ∧ d = a + k * m := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro hd
      by_cases hda : AperyMembership n m d
      · exact ⟨d, 0, hda, by simp⟩
      have hsub : m ≤ d ∧ Generated n (d - m) := by
        by_contra h
        exact hda ⟨hd, h⟩
      obtain ⟨a, k, ha, hak⟩ := ih (d - m) (by omega) hsub.2
      refine ⟨a, k + 1, ha, ?_⟩
      rw [Nat.add_mul, one_mul]
      omega

def blockGenerators (n : Vector) : Fin 3 → ℕ := ![n 0, n 1, n 2]

/-- The numerical bridge needed in the three-plus-one branch: preserving
the two critical bounds of a rectangular three-generator block leaves no
room for a new generator in a symmetric numerical semigroup. -/
theorem rectangle_size_forces_block_membership (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (h₁ : Covered n 1) (h₂ : Covered n 2)
    (hsize : n 0 = criticalExponent n 1 * criticalExponent n 2) :
    ∀ d, Generated n d → Generated (blockGenerators n) d := by
  let B : Finset ℕ := Finset.univ.image (fun i : BoxIndex n => weight n (boxVector n i))
  have hsub : B ⊆ aperyFinset n hc (n 0) := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (mem_aperyFinset n hc _ _).mpr (box_weight_mem_apery n hc hgap hn hsym h₁ h₂ i)
  have hcardB : B.card = criticalExponent n 1 * criticalExponent n 2 := by
    dsimp only [B]
    rw [Finset.card_image_of_injective _ (box_weight_injective n hn)]
    simp
  have hm : Generated n (n 0) := by simpa using generated_mul_generator n 0 1
  have hcardA := aperyFinset_card n hc (n 0) hm
  have heq : B = aperyFinset n hc (n 0) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardA, hcardB, hsize])
  intro d hd
  obtain ⟨a, k, ha, hak⟩ := exists_apery_remainder n (n 0) (hn 0) d hd
  have haB : a ∈ B := by rw [heq]; exact (mem_aperyFinset n hc _ _).mpr ha
  obtain ⟨i, _, hia⟩ := Finset.mem_image.mp haB
  have hbox : weight n (boxVector n i) = i.1.val * n 1 + i.2.val * n 2 := by
    simp [weight, boxVector, Fin.sum_univ_succ]
  refine ⟨![k, i.1.val, i.2.val], ?_⟩
  have hdegree : d = i.1.val * n 1 + i.2.val * n 2 + k * n 0 := by
    rw [hak, ← hia, hbox]
  simpa [weight, blockGenerators, Fin.sum_univ_succ, add_assoc, add_comm, add_left_comm]
    using hdegree.symm

theorem fourth_generator_mem_block (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (h₁ : Covered n 1) (h₂ : Covered n 2)
    (hsize : n 0 = criticalExponent n 1 * criticalExponent n 2) :
    Generated (blockGenerators n) (n 3) := by
  apply rectangle_size_forces_block_membership n hc hgap hn hsym h₁ h₂ hsize
  simpa using generated_mul_generator n 3 1

section Scaling

def scaledGenerators (t : Fin 3 → ℕ) (q h : ℕ) : Vector := ![q * t 0, q * t 1, q * t 2, h]

def unscaledGenerators (t : Fin 3 → ℕ) (h : ℕ) : Vector := ![t 0, t 1, t 2, h]

def baseWeight (t : Fin 3 → ℕ) (u : Vector) : ℕ := u 0 * t 0 + u 1 * t 1 + u 2 * t 2

theorem weight_scaled (t : Fin 3 → ℕ) (q h : ℕ) (u : Vector) :
    weight (scaledGenerators t q h) u = q * baseWeight t u + u 3 * h := by
  simp [weight, scaledGenerators, baseWeight, Fin.sum_univ_succ]
  ring

theorem weight_unscaled (t : Fin 3 → ℕ) (h : ℕ) (u : Vector) :
    weight (unscaledGenerators t h) u = baseWeight t u + u 3 * h := by
  simp [weight, unscaledGenerators, baseWeight, Fin.sum_univ_succ]
  omega

def normalizeFactor (q : ℕ) (u : Vector) : Vector := ![u 0, u 1, u 2, u 3 / q]

def scaleLastFactor (q : ℕ) (u : Vector) : Vector := ![u 0, u 1, u 2, q * u 3]

def scaleFirstFactors (q : ℕ) (u : Vector) : Vector := ![q * u 0, q * u 1, q * u 2, u 3]

/-- Divisibility forces the last coefficient of every actual factorization
of a q-multiple to be itself a q-multiple. -/
theorem normalize_factorization (t : Fin 3 → ℕ) (q h : ℕ) (hq : 0 < q)
    (hcop : Nat.Coprime q h) (u : Vector) (x : ℕ)
    (hu : weight (scaledGenerators t q h) u = q * x) :
    weight (unscaledGenerators t h) (normalizeFactor q u) = x ∧
      q * (u 3 / q) = u 3 := by
  have hu' : q * baseWeight t u + u 3 * h = q * x := by simpa only [weight_scaled] using hu
  have hmod : (u 3 * h) % q = 0 := by
    have hm := congrArg (fun z : ℕ => z % q) hu'
    simpa [Nat.add_mod] using hm
  have hdiv : q ∣ u 3 := hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod)
  have hcancel : q * (u 3 / q) = u 3 := by
    simpa only [Nat.mul_comm] using Nat.div_mul_cancel hdiv
  have hw : baseWeight t u + (u 3 / q) * h = x := by
    apply Nat.eq_of_mul_eq_mul_left hq
    calc
      q * (baseWeight t u + (u 3 / q) * h) = q * baseWeight t u + (q * (u 3 / q)) * h := by ring
      _ = q * x := by rw [hcancel]; exact hu'
  refine ⟨?_, hcancel⟩
  simpa [weight_unscaled, baseWeight, normalizeFactor] using hw

theorem generated_scaled_multiple_iff (t : Fin 3 → ℕ) (q h : ℕ) (hq : 0 < q)
    (hcop : Nat.Coprime q h) (x : ℕ) :
    Generated (scaledGenerators t q h) (q * x) ↔ Generated (unscaledGenerators t h) x := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨normalizeFactor q u, (normalize_factorization t q h hq hcop u x hu).1⟩
  · rintro ⟨u, hu⟩
    refine ⟨scaleLastFactor q u, ?_⟩
    rw [weight_scaled]
    have hw : baseWeight t u + u 3 * h = x := by simpa only [weight_unscaled] using hu
    change q * baseWeight t (scaleLastFactor q u) + (scaleLastFactor q u) 3 * h = q * x
    simp [baseWeight, scaleLastFactor]
    rw [← hw]
    unfold baseWeight
    ring

theorem generated_unscaled_of_scaled (t : Fin 3 → ℕ) (q h x : ℕ)
    (hx : Generated (scaledGenerators t q h) x) : Generated (unscaledGenerators t h) x := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨scaleFirstFactors q u, ?_⟩
  rw [weight_unscaled]
  rw [weight_scaled] at hu
  simp [baseWeight, scaleFirstFactors]
  rw [← hu]
  unfold baseWeight
  ring

theorem unscaled_cofinite (t : Fin 3 → ℕ) (q h : ℕ)
    (hc : CofiniteGenerated (scaledGenerators t q h)) :
    CofiniteGenerated (unscaledGenerators t h) := by
  apply hc.subset
  intro x hx hgen
  exact hx (generated_unscaled_of_scaled t q h x hgen)

theorem scaled_positive (t : Fin 3 → ℕ) (q h : ℕ) (ht : ∀ i, 0 < t i)
    (hq : 0 < q) (hh : 0 < h) : ∀ i, 0 < scaledGenerators t q h i := by
  intro i
  fin_cases i
  · exact Nat.mul_pos hq (ht 0)
  · exact Nat.mul_pos hq (ht 1)
  · exact Nat.mul_pos hq (ht 2)
  · exact hh

theorem apery_scaled_of_unscaled (t : Fin 3 → ℕ) (q h : ℕ) (hq : 0 < q)
    (hcop : Nat.Coprime q h) {x : ℕ}
    (hx : AperyMembership (unscaledGenerators t h) h x) :
    AperyMembership (scaledGenerators t q h) h (q * x) := by
  refine ⟨(generated_scaled_multiple_iff t q h hq hcop x).mpr hx.1, ?_⟩
  rintro ⟨hle, u, hu⟩
  let u' := u + Pi.single 3 1
  have hu' : weight (scaledGenerators t q h) u' = q * x := by
    dsimp only [u']
    rw [weight_add, weight_single, one_mul]
    change weight (scaledGenerators t q h) u + h = q * x
    omega
  have hnorm := normalize_factorization t q h hq hcop u' x hu'
  let v := normalizeFactor q u'
  have hv : weight (unscaledGenerators t h) v = x := hnorm.1
  have hv3 : 0 < v 3 := by
    change 0 < u' 3 / q
    have hu3 : 0 < u' 3 := by simp [u']
    by_contra hzero
    have hz : u' 3 / q = 0 := Nat.eq_zero_of_not_pos hzero
    have hc := hnorm.2
    rw [hz, mul_zero] at hc
    omega
  let w := v - Pi.single 3 1
  have hdecomp : Pi.single 3 1 + w = v := single_add_sub_eq v 3 1 (by omega)
  have hw := congrArg (weight (unscaledGenerators t h)) hdecomp
  rw [weight_add, weight_single, one_mul, hv] at hw
  change h + weight (unscaledGenerators t h) w = x at hw
  exact hx.2 ⟨by omega, w, by omega⟩

theorem apery_scaled_iff (t : Fin 3 → ℕ) (q h : ℕ)
    (ht : ∀ i, 0 < t i) (hq : 0 < q) (hh : 0 < h) (hcop : Nat.Coprime q h) (a : ℕ) :
    AperyMembership (scaledGenerators t q h) h a ↔
      ∃ x, AperyMembership (unscaledGenerators t h) h x ∧ a = q * x := by
  constructor
  · intro ha
    obtain ⟨u, hu⟩ := ha.1
    have hu3 := apery_factorization_parameter_zero (scaledGenerators t q h)
      (scaled_positive t q h ht hq hh) 3 ha hu
    let x := baseWeight t u
    have haeq : a = q * x := by simpa only [weight_scaled, hu3, zero_mul, add_zero] using hu.symm
    refine ⟨x, ⟨?_, ?_⟩, haeq⟩
    · refine ⟨![u 0, u 1, u 2, 0], ?_⟩
      simp [weight_unscaled, baseWeight, x]
    · rintro ⟨hle, hx⟩
      have hs := (generated_scaled_multiple_iff t q h hq hcop (x - h)).mpr hx
      have hs' : Generated (scaledGenerators t q h) ((q - 1) * h) := by
        simpa [scaledGenerators] using
          generated_mul_generator (scaledGenerators t q h) 3 (q - 1)
      have hgen := generated_add hs hs'
      have hsum : q * (x - h) + (q - 1) * h + h = a := by
        calc
          _ = q * (x - h) + (q - 1 + 1) * h := by ring
          _ = q * (x - h) + q * h := by
            have hq' : q - 1 + 1 = q := by omega
            rw [hq']
          _ = a := by rw [← Nat.mul_add, Nat.sub_add_cancel hle, ← haeq]
      apply ha.2
      exact ⟨by omega, by convert hgen using 1; omega⟩
  · rintro ⟨x, hx, rfl⟩
    exact apery_scaled_of_unscaled t q h hq hcop hx

theorem apery_top_scaled (t : Fin 3 → ℕ) (q h : ℕ)
    (ht : ∀ i, 0 < t i) (hq : 0 < q) (hh : 0 < h) (hcop : Nat.Coprime q h)
    (hcS : CofiniteGenerated (scaledGenerators t q h))
    (hcU : CofiniteGenerated (unscaledGenerators t h))
    (hgS : ∃ g, ¬ Generated (scaledGenerators t q h) g)
    (hgU : ∃ g, ¬ Generated (unscaledGenerators t h) g) :
    actualFrobenius (scaledGenerators t q h) hcS + h =
      q * (actualFrobenius (unscaledGenerators t h) hcU + h) := by
  have htopS := actualFrobenius_add_mem_apery (scaledGenerators t q h) hcS hgS hh
  have htopU := actualFrobenius_add_mem_apery (unscaledGenerators t h) hcU hgU hh
  have hlower := apery_le_actualFrobenius_add (scaledGenerators t q h) hcS
    (apery_scaled_of_unscaled t q h hq hcop htopU)
  obtain ⟨u, hu, heq⟩ := (apery_scaled_iff t q h ht hq hh hcop _).mp htopS
  have hub := apery_le_actualFrobenius_add (unscaledGenerators t h) hcU hu
  apply Nat.le_antisymm
  · rw [heq]
    exact Nat.mul_le_mul_left q hub
  · exact hlower

/-- Symmetry descends through a primitive scaling of the first block,
even when h is not yet known to belong to that block. -/
theorem unscaled_standardSymmetric (t : Fin 3 → ℕ) (q h : ℕ)
    (ht : ∀ i, 0 < t i) (hq : 0 < q) (hh : 0 < h) (hcop : Nat.Coprime q h)
    (hcS : CofiniteGenerated (scaledGenerators t q h))
    (hcU : CofiniteGenerated (unscaledGenerators t h))
    (hgS : ∃ g, ¬ Generated (scaledGenerators t q h) g)
    (hgU : ∃ g, ¬ Generated (unscaledGenerators t h) g)
    (hsym : StandardSymmetric (scaledGenerators t q h) hcS) :
    StandardSymmetric (unscaledGenerators t h) hcU := by
  have hmS : Generated (scaledGenerators t q h) h := by
    simpa [scaledGenerators] using generated_mul_generator (scaledGenerators t q h) 3 1
  have hmU : Generated (unscaledGenerators t h) h := by
    simpa [unscaledGenerators] using generated_mul_generator (unscaledGenerators t h) 3 1
  apply aperyComplements_implies_standardSymmetric (unscaledGenerators t h) hcU hgU hh hmU
  intro a ha
  have haS := apery_scaled_of_unscaled t q h hq hcop ha
  have hmirror := standardSymmetric_implies_aperyComplements (scaledGenerators t q h)
    hcS hgS hsym hh hmS _ haS
  obtain ⟨b, hb, hbeq⟩ := (apery_scaled_iff t q h ht hq hh hcop _).mp hmirror
  have htop := apery_top_scaled t q h ht hq hh hcop hcS hcU hgS hgU
  have hdiff : actualFrobenius (scaledGenerators t q h) hcS + h - q * a =
      q * (actualFrobenius (unscaledGenerators t h) hcU + h - a) := by
    rw [htop, Nat.mul_sub_left_distrib]
  have hbval : b = actualFrobenius (unscaledGenerators t h) hcU + h - a := by
    apply Nat.eq_of_mul_eq_mul_left hq
    exact hbeq.symm.trans hdiff
  simpa only [← hbval] using hb

@[simp] theorem scaledGenerators_castSucc (t : Fin 3 → ℕ) (q h : ℕ) (i : Fin 3) :
    scaledGenerators t q h i.castSucc = q * t i := by fin_cases i <;> rfl

@[simp] theorem unscaledGenerators_castSucc (t : Fin 3 → ℕ) (h : ℕ) (i : Fin 3) :
    unscaledGenerators t h i.castSucc = t i := by fin_cases i <;> rfl

@[simp] theorem normalizeFactor_castSucc (q : ℕ) (u : Vector) (i : Fin 3) :
    normalizeFactor q u i.castSucc = u i.castSucc := by fin_cases i <;> rfl

@[simp] theorem scaleLastFactor_castSucc (q : ℕ) (u : Vector) (i : Fin 3) :
    scaleLastFactor q u i.castSucc = u i.castSucc := by fin_cases i <;> rfl

theorem weight_scaleLastFactor (t : Fin 3 → ℕ) (q h : ℕ) (u : Vector) :
    weight (scaledGenerators t q h) (scaleLastFactor q u) =
      q * weight (unscaledGenerators t h) u := by
  simp [weight_scaled, weight_unscaled, baseWeight, scaleLastFactor]
  ring

/-- All actual critical multiples of the first three generators are
preserved by the scaling; the last factorization coefficient is divided by q. -/
theorem criticalMultiple_scaled_iff (t : Fin 3 → ℕ) (q h : ℕ)
    (hq : 0 < q) (hcop : Nat.Coprime q h) (i : Fin 3) (c : ℕ) :
    CriticalMultiple (scaledGenerators t q h) i.castSucc c ↔
      CriticalMultiple (unscaledGenerators t h) i.castSucc c := by
  constructor
  · rintro ⟨hc, w, hwi, hww⟩
    have hqweight : weight (scaledGenerators t q h) w = q * (c * t i) := by
      rw [hww, scaledGenerators_castSucc]
      ring
    have hnorm := normalize_factorization t q h hq hcop w (c * t i) hqweight
    refine ⟨hc, normalizeFactor q w, by simpa only [normalizeFactor_castSucc] using hwi, ?_⟩
    simpa only [unscaledGenerators_castSucc] using hnorm.1
  · rintro ⟨hc, w, hwi, hww⟩
    refine ⟨hc, scaleLastFactor q w, by simpa only [scaleLastFactor_castSucc] using hwi, ?_⟩
    rw [weight_scaleLastFactor, hww, unscaledGenerators_castSucc, scaledGenerators_castSucc]
    ring

theorem criticalExponent_scaled_eq (t : Fin 3 → ℕ) (q h : ℕ)
    (hq : 0 < q) (hcop : Nat.Coprime q h) (i : Fin 3) :
    criticalExponent (scaledGenerators t q h) i.castSucc =
      criticalExponent (unscaledGenerators t h) i.castSucc := by
  unfold criticalExponent
  congr 1
  ext c
  exact criticalMultiple_scaled_iff t q h hq hcop i c

theorem covered_unscaled_of_scaled (t : Fin 3 → ℕ) (q h : ℕ)
    (hq : 0 < q) (hcop : Nat.Coprime q h) (i : Fin 3)
    (hcover : Covered (scaledGenerators t q h) i.castSucc) :
    Covered (unscaledGenerators t h) i.castSucc := by
  obtain ⟨w, hwi, hww, hwp⟩ := hcover
  have hqweight : weight (scaledGenerators t q h) w =
      q * (criticalExponent (scaledGenerators t q h) i.castSucc * t i) := by
    rw [hww, scaledGenerators_castSucc]
    ring
  have hnorm := normalize_factorization t q h hq hcop w _ hqweight
  refine ⟨normalizeFactor q w, by simpa only [normalizeFactor_castSucc] using hwi, ?_, ?_⟩
  · rw [unscaledGenerators_castSucc, ← criticalExponent_scaled_eq t q h hq hcop i]
    exact hnorm.1
  · change 0 < w 0
    exact hwp

theorem base_two_le_of_scaled_minimal (t : Fin 3 → ℕ) (q h : ℕ)
    (ht : ∀ i, 0 < t i) (hmin : MinimalGenerators (scaledGenerators t q h)) :
    ∀ i, 2 ≤ t i := by
  intro i
  by_contra hsmall
  have hti : t i = 1 := by have := ht i; omega
  obtain ⟨j, hji⟩ := exists_ne i
  have hne : j.castSucc ≠ i.castSucc := by
    intro heq
    exact hji (Fin.ext (congrArg (fun z : Fin 4 => z.val) heq))
  apply hmin j.castSucc
  refine ⟨Pi.single i.castSucc (t j), ?_, ?_⟩
  · simp [Pi.single_eq_of_ne hne]
  · rw [weight_single, scaledGenerators_castSucc, scaledGenerators_castSucc, hti]
    simp [Nat.mul_comm]

theorem one_not_generated_of_two_le (n : Vector) (hn : ∀ i, 2 ≤ n i) : ¬ Generated n 1 := by
  rintro ⟨u, hu⟩
  have hu0 : u = 0 := by
    funext i
    change u i = 0
    by_contra hne
    have hui : 1 ≤ u i := by omega
    have hmul : 2 ≤ u i * n i := by simpa using Nat.mul_le_mul hui (hn i)
    have hle := coordinate_mul_le_weight n u i
    rw [hu] at hle
    omega
  rw [hu0, weight_zero] at hu
  omega

/-- The scaled numerical bridge with every extra input accounted for:
the only size input is the preserved actual critical-product identity. -/
theorem scaled_symmetric_forces_block_membership (t : Fin 3 → ℕ) (q h : ℕ)
    (ht : ∀ i, 0 < t i) (hq : 0 < q) (hh : 0 < h) (hcop : Nat.Coprime q h)
    (hcS : CofiniteGenerated (scaledGenerators t q h))
    (hmin : MinimalGenerators (scaledGenerators t q h))
    (hsym : StandardSymmetric (scaledGenerators t q h) hcS)
    (h₁ : Covered (scaledGenerators t q h) 1) (h₂ : Covered (scaledGenerators t q h) 2)
    (hsize : t 0 = criticalExponent (scaledGenerators t q h) 1 *
      criticalExponent (scaledGenerators t q h) 2) : Generated t h := by
  let hcU := unscaled_cofinite t q h hcS
  have hnS := scaled_positive t q h ht hq hh
  have hgS : ∃ g, ¬ Generated (scaledGenerators t q h) g :=
    ⟨1, one_not_generated_of_minimal (scaledGenerators t q h) hnS hmin⟩
  have ht2 := base_two_le_of_scaled_minimal t q h ht hmin
  have hh2 : 2 ≤ h := by
    simpa [scaledGenerators] using two_le_minimal_generator (scaledGenerators t q h) hnS hmin 3
  have hnU2 : ∀ i, 2 ≤ unscaledGenerators t h i := by
    intro i
    fin_cases i
    · exact ht2 0
    · exact ht2 1
    · exact ht2 2
    · exact hh2
  have hnU : ∀ i, 0 < unscaledGenerators t h i := fun i => lt_of_lt_of_le (by decide) (hnU2 i)
  have hgU : ∃ g, ¬ Generated (unscaledGenerators t h) g :=
    ⟨1, one_not_generated_of_two_le (unscaledGenerators t h) hnU2⟩
  have hsymU := unscaled_standardSymmetric t q h ht hq hh hcop hcS hcU hgS hgU hsym
  have hcover1 : Covered (unscaledGenerators t h) 1 :=
    covered_unscaled_of_scaled t q h hq hcop (1 : Fin 3) h₁
  have hcover2 : Covered (unscaledGenerators t h) 2 :=
    covered_unscaled_of_scaled t q h hq hcop (2 : Fin 3) h₂
  have hsizeU : unscaledGenerators t h 0 = criticalExponent (unscaledGenerators t h) 1 *
      criticalExponent (unscaledGenerators t h) 2 := by
    change t 0 = _
    have hc1 : criticalExponent (scaledGenerators t q h) 1 =
        criticalExponent (unscaledGenerators t h) 1 := criticalExponent_scaled_eq t q h hq hcop (1 : Fin 3)
    have hc2 : criticalExponent (scaledGenerators t q h) 2 =
        criticalExponent (unscaledGenerators t h) 2 := criticalExponent_scaled_eq t q h hq hcop (2 : Fin 3)
    rw [← hc1, ← hc2]
    exact hsize
  have hmem := fourth_generator_mem_block (unscaledGenerators t h) hcU hgU hnU hsymU
    hcover1 hcover2 hsizeU
  have hblock : blockGenerators (unscaledGenerators t h) = t := by
    funext i
    fin_cases i <;> rfl
  rw [hblock] at hmem
  simpa [unscaledGenerators] using hmem

end Scaling

end E4.Classification.PurePairSymmetry
