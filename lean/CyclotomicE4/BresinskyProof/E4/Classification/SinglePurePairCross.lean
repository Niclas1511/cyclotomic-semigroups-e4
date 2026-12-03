module

public import CyclotomicE4.BresinskyProof.E4.Classification.DualPurePair

/-!
# A mutual pure pair and two crossing critical witnesses

Actual Apéry top-coordinate rigidity and saturation on pair-gcd multiples
force the two remaining critical degrees to coincide. This supplies the
second mutual pure pair and hence an actual complete-intersection
presentation. No auxiliary symmetry or gluing assertion is an input.
-/

@[expose] public section
namespace E4.Classification.SinglePurePairCross

open Cyclotomic Cyclotomic.Stretched

abbrev Vector := Fin 4 → ℕ

/-- The third coordinate is rigid in every actual n₂-Apéry fiber once
its genuine critical witness uses parameter two. -/
theorem apery_three_coordinate_unique (n : Vector) (hn : ∀ i, 0 < n i)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w₃ : Vector) (hw₃ : weight n w₃ = criticalExponent n 3 * n 3)
    (hp₃ : 0 < w₃ 2) {d : ℕ} (hd : AperyMembership n (n 2) d)
    {u v : Vector} (hu : weight n u = d) (hv : weight n v = d) : u 3 = v 3 := by
  have hu2 := apery_factorization_parameter_zero n hn 2 hd hu
  have hv2 := apery_factorization_parameter_zero n hn 2 hd hv
  have hu3 := apery_coordinate_lt_of_critical_witness n hn 2 3 w₃ hw₃ hp₃ hd hu
  have hv3 := apery_coordinate_lt_of_critical_witness n hn 2 3 w₃ hw₃ hp₃ hd hv
  have he := DualPurePair.normal_plane_weight_injective n hn hpair01
    (DualPurePair.normalize_pair_zero n u) (DualPurePair.normalize_pair_zero n v)
    (by simpa [DualPurePair.normalize_pair_zero] using
      Nat.mod_lt (u 0) (criticalExponent_pos n hn 0))
    (by simpa [DualPurePair.normalize_pair_zero] using
      Nat.mod_lt (v 0) (criticalExponent_pos n hn 0))
    (by simpa [DualPurePair.normalize_pair_zero] using hu2)
    (by simpa [DualPurePair.normalize_pair_zero] using hv2)
    (by simpa [DualPurePair.normalize_pair_zero] using hu3)
    (by simpa [DualPurePair.normalize_pair_zero] using hv3)
    (by rw [DualPurePair.normalize_pair_zero_weight n hpair01,
      DualPurePair.normalize_pair_zero_weight n hpair01, hu, hv])
  simpa [DualPurePair.normalize_pair_zero] using congrFun he 3

/-- Symmetry forces the extremal third coordinate even without a pure
critical relation between variables two and three. -/
theorem apery_top_three_coordinate (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w₃ : Vector) (hw₃ : weight n w₃ = criticalExponent n 3 * n 3)
    (hp₃ : 0 < w₃ 2) {u : Vector}
    (hu : weight n u = actualFrobenius n hc + n 2) :
    u 3 = criticalExponent n 3 - 1 := by
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 2)
  have hbound := apery_coordinate_lt_of_critical_witness n hn 2 3 w₃ hw₃ hp₃ htop hu
  have hk : criticalExponent n 3 - 1 < criticalExponent n 3 := by
    have hp := criticalExponent_pos n hn 3
    omega
  have hpure := subcritical_pure_mem_apery n hn 2 3 (by decide) _ hk
  have hm : Generated n (n 2) := by simpa using generated_mul_generator n (2 : Fin 4) 1
  obtain ⟨v, hv⟩ := (standardSymmetric_implies_aperyComplements n hc hgap hsym
    (hn 2) hm _ hpure).1
  let z : Vector := Pi.single 3 (criticalExponent n 3 - 1) + v
  have hz : weight n z = actualFrobenius n hc + n 2 := by
    rw [weight_add, weight_single, hv]
    have hsmall := apery_le_actualFrobenius_add n hc hpure
    omega
  have he := apery_three_coordinate_unique n hn hpair01 w₃ hw₃ hp₃ htop hu hz
  have hz3 : z 3 = criticalExponent n 3 - 1 + v 3 := by simp [z]
  omega

/-- A genuine pair remainder in the top decomposition. Its membership
in an auxiliary Apéry set is deliberately not asserted or assumed. -/
theorem top_pair_remainder (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w₃ : Vector) (hw₃ : weight n w₃ = criticalExponent n 3 * n 3)
    (hp₃ : 0 < w₃ 2) :
    ∃ A, Generated ![n 0, n 1] A ∧
      actualFrobenius n hc + n 2 = A + (criticalExponent n 3 - 1) * n 3 := by
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 2)
  obtain ⟨u, hu⟩ := htop.1
  have hu2 := apery_factorization_parameter_zero n hn 2 htop hu
  have hu3 := apery_top_three_coordinate n hc hgap hn hsym hpair01 w₃ hw₃ hp₃ hu
  refine ⟨u 0 * n 0 + u 1 * n 1,
    (generated_pair_iff _ _ _).mpr ⟨u 0, u 1, rfl⟩, ?_⟩
  rw [split_weight_four, hu2, hu3] at hu
  simpa only [zero_mul, add_zero] using hu.symm

/-- Interchange the last two coordinates while fixing the first pair. -/
noncomputable def lastSwap : Equiv.Perm (Fin 4) := Equiv.swap 2 3

@[simp] theorem lastSwap_zero : lastSwap 0 = 0 := by decide
@[simp] theorem lastSwap_one : lastSwap 1 = 1 := by decide
@[simp] theorem lastSwap_two : lastSwap 2 = 3 := by decide
@[simp] theorem lastSwap_three : lastSwap 3 = 2 := by decide

/-- The two actual pair remainders differ by the two actual critical
degrees; no equality of the remainders is used in the argument below. -/
theorem top_pair_remainders_relation (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w₂ w₃ : Vector) (hw₂ : weight n w₂ = criticalExponent n 2 * n 2)
    (hw₃ : weight n w₃ = criticalExponent n 3 * n 3)
    (hp₂ : 0 < w₂ 3) (hp₃ : 0 < w₃ 2) :
    ∃ A B, Generated ![n 0, n 1] A ∧ Generated ![n 0, n 1] B ∧
      A + criticalExponent n 3 * n 3 = B + criticalExponent n 2 * n 2 := by
  obtain ⟨A, hA, hEqA⟩ := top_pair_remainder n hc hgap hn hsym hpair01 w₃ hw₃ hp₃
  let m := fun i => n (lastSwap i)
  let v := fun i => w₂ (lastSwap i)
  have hwv : weight m v = criticalExponent m 3 * m 3 := by
    rw [E4.weight_reindex, criticalExponent_reindex]
    simpa [v, m] using hw₂
  have hpairm : criticalExponent m 0 * m 0 = criticalExponent m 1 * m 1 := by
    simpa only [criticalExponent_reindex, m, lastSwap_zero, lastSwap_one] using hpair01
  obtain ⟨B, hB, hEqB⟩ := top_pair_remainder m (E4.cofinite_reindex lastSwap n hc)
    (by simpa only [m, E4.generated_reindex] using hgap)
    (fun i => hn (lastSwap i)) (standardSymmetric_reindex lastSwap n hc hsym)
    hpairm v hwv (by simpa [v] using hp₂)
  simp only [m, lastSwap_zero, lastSwap_one] at hB
  simp only [m, criticalExponent_reindex,
    lastSwap_two, lastSwap_three] at hEqB
  rw [actualFrobenius_reindex lastSwap n hc] at hEqB
  refine ⟨A, B, hA, hB, ?_⟩
  have h2 : criticalExponent n 2 - 1 + 1 = criticalExponent n 2 := by
    have hp := criticalExponent_pos n hn 2
    omega
  have h3 : criticalExponent n 3 - 1 + 1 = criticalExponent n 3 := by
    have hp := criticalExponent_pos n hn 3
    omega
  nlinarith [congrArg (fun z => z * n 2) h2, congrArg (fun z => z * n 3) h3]

theorem pair_gcd_divides (n : Vector) {d : ℕ} (hd : Generated ![n 0, n 1] d) :
    Nat.gcd (n 0) (n 1) ∣ d := by
  obtain ⟨s, t, h⟩ := (generated_pair_iff _ _ _).mp hd
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (n 0) (n 1)) s)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (n 0) (n 1)) t)

/-- Every actual generated multiple of the first-pair gcd already has a
genuine representation in that pair, by intrinsic pure-pair saturation. -/
theorem generated_divisible_pair_degree (n : Vector) (hn : ∀ i, 0 < n i)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    {d : ℕ} (hd : Generated n d) (hdiv : Nat.gcd (n 0) (n 1) ∣ d) :
    Generated ![n 0, n 1] d := by
  obtain ⟨x, hx⟩ := hdiv
  have hnormal := (pure_critical_pair_gcd_membership n hn
    (by decide : (0 : Fin 4) ≠ 1) (criticalExponent n 1) hpair01 x).mp (hx ▸ hd)
  obtain ⟨s, t, hst⟩ := (generated_pair_iff _ _ _).mp hnormal
  have hnorm := critical_pure_relation_normalization n hn
    (by decide : (0 : Fin 4) ≠ 1) (criticalExponent n 1) hpair01
  apply (generated_pair_iff _ _ _).mpr
  refine ⟨s, t, ?_⟩
  calc
    d = Nat.gcd (n 0) (n 1) * x := hx
    _ = Nat.gcd (n 0) (n 1) * (s * criticalExponent n 1 + t * criticalExponent n 0) := by rw [hst]
    _ = s * (criticalExponent n 1 * Nat.gcd (n 0) (n 1)) +
        t * (criticalExponent n 0 * Nat.gcd (n 0) (n 1)) := by ring
    _ = s * n 0 + t * n 1 := by rw [← hnorm.1, ← hnorm.2]

/-- Two positive crossing critical witnesses force the second pair of
critical degrees to coincide. The gcd-divisibility contradiction treats
the strict coefficient case; intrinsic reciprocal rigidity treats the rest. -/
theorem crossing_critical_degrees_equal (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w₂ w₃ : Vector) (_hs₂ : w₂ 2 = 0) (hs₃ : w₃ 3 = 0)
    (hw₂ : weight n w₂ = criticalExponent n 2 * n 2)
    (hw₃ : weight n w₃ = criticalExponent n 3 * n 3)
    (hp₂ : 0 < w₂ 3) (hp₃ : 0 < w₃ 2) :
    criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3 := by
  have hge : criticalExponent n 2 ≤ w₃ 2 := by
    by_contra hnot
    have hlt : w₃ 2 < criticalExponent n 2 := by omega
    obtain ⟨A, B, hA, hB, hAB⟩ := top_pair_remainders_relation n hc hgap hn hsym
      hpair01 w₂ w₃ hw₂ hw₃ hp₂ hp₃
    let G := w₃ 0 * n 0 + w₃ 1 * n 1
    have hG : Generated ![n 0, n 1] G := (generated_pair_iff _ _ _).mpr
      ⟨w₃ 0, w₃ 1, rfl⟩
    have hrow : criticalExponent n 3 * n 3 = G + w₃ 2 * n 2 := by
      rw [split_weight_four, hs₃] at hw₃
      simpa only [G, zero_mul, add_zero] using hw₃.symm
    let r := criticalExponent n 2 - w₃ 2
    have hrpos : 0 < r := by dsimp [r]; omega
    have hrlt : r < criticalExponent n 2 := by dsimp [r]; omega
    have hradd : r + w₃ 2 = criticalExponent n 2 := by dsimp [r]; omega
    have hdegree : A + G = B + r * n 2 := by
      nlinarith [congrArg (fun z => z * n 2) hradd]
    have hdiv : Nat.gcd (n 0) (n 1) ∣ r * n 2 := by
      have h1 : Nat.gcd (n 0) (n 1) ∣ A + G := dvd_add (pair_gcd_divides n hA)
        (pair_gcd_divides n hG)
      rw [hdegree] at h1
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h1 (pair_gcd_divides n hB)
    have hpair := generated_divisible_pair_degree n hn hpair01
      (generated_mul_generator n (2 : Fin 4) r) hdiv
    obtain ⟨s, t, hst⟩ := (generated_pair_iff _ _ _).mp hpair
    have hcrit : CriticalMultiple n 2 r := by
      refine ⟨hrpos, ![s, t, 0, 0], by simp, ?_⟩
      simpa [split_weight_four] using hst.symm
    have hmin := criticalExponent_le hcrit
    omega
  have h := reciprocal_critical_witnesses_force_pure_pair n hn
    (by decide : (3 : Fin 4) ≠ 2) w₃ w₂ hs₃ hw₃ hw₂ hge hp₂
  rw [h.1, weight_single] at hw₃
  exact hw₃

/-- Bresinsky's crossing subcase for one mutual pure critical pair gives
a genuine full complete-intersection presentation. -/
theorem single_pure_pair_cross_completeIntersection (K : Type*) [Field K]
    (n : Vector) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (w₂ w₃ : Vector) (hs₂ : w₂ 2 = 0) (hs₃ : w₃ 3 = 0)
    (hw₂ : weight n w₂ = criticalExponent n 2 * n 2)
    (hw₃ : weight n w₃ = criticalExponent n 3 * n 3)
    (hp₂ : 0 < w₂ 3) (hp₃ : 0 < w₃ 2) :
    HasCompleteIntersectionPresentation (K := K) n := by
  have hgap : ∃ g, ¬ Generated n g := ⟨1, one_not_generated n hn hminimal⟩
  exact DualPurePair.dual_pure_pair_completeIntersection K n hc hn hminimal hsym hpair01
    (crossing_critical_degrees_equal n hc hgap hn hsym hpair01 w₂ w₃
      hs₂ hs₃ hw₂ hw₃ hp₂ hp₃)

end E4.Classification.SinglePurePairCross
