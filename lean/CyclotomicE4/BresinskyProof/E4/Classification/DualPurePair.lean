module

public import CyclotomicE4.BresinskyProof.E4.Classification.PurePair
public import CyclotomicE4.BresinskyProof.E4.Classification.ExponentSplits
public import CyclotomicE4.BresinskyProof.E4.Classification.PurePairMembership
public import CyclotomicE4.BresinskyProof.E4.Classification.Transport

/-!
# Two mutual intrinsic pure critical pairs force a complete intersection

Actual symmetry and actual critical minimality supply the arithmetic
gluing data. Apéry coordinate rigidity, protection of the smaller pure
powers after adjoining a pair gcd, and the resulting complete-intersection
presentation are all proved without a proposed presentation as an input.
-/

@[expose] public section
namespace E4.Classification.DualPurePair

open Cyclotomic Cyclotomic.Stretched

abbrev Vector := Fin 4 → ℕ

/-- A large pure power of variable one cannot have a normal representation
in variables zero and three: the pure pair creates a forbidden subcritical
factorization of the third-variable weight. -/
theorem pure_one_normal_plane_impossible (n : Vector) (hn : ∀ i, 0 < n i)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (k : ℕ) (hk : criticalExponent n 1 ≤ k) (v : Vector)
    (hv0 : v 0 < criticalExponent n 0) (hv1 : v 1 = 0) (hv2 : v 2 = 0)
    (hv3 : v 3 < criticalExponent n 3)
    (hweight : k * n 1 = weight n v) : False := by
  let q : Vector := ![criticalExponent n 0 - v 0, k - criticalExponent n 1, 0, 0]
  have h0 : criticalExponent n 0 - v 0 + v 0 = criticalExponent n 0 := by omega
  have h1 : k - criticalExponent n 1 + criticalExponent n 1 = k := by omega
  have hq : weight n q = v 3 * n 3 := by
    rw [split_weight_four, hv1, hv2] at hweight
    simp only [q, split_weight_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, add_zero]
    nlinarith [congrArg (fun z => z * n 0) h0, congrArg (fun z => z * n 1) h1]
  have he := pure_factorization_unique n hn hq hv3
  have he0 := congrFun he 0
  have hq0 : 0 < q 0 := by change 0 < criticalExponent n 0 - v 0; omega
  simp only [Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3)] at he0
  omega

/-- One pure side in a normal-plane equality already forces equality. -/
theorem normal_plane_pure_side_eq (n : Vector) (hn : ∀ i, 0 < n i)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (u v : Vector) (hu0 : u 0 < criticalExponent n 0)
    (hv0 : v 0 < criticalExponent n 0) (hu2 : u 2 = 0) (hv2 : v 2 = 0)
    (hu3 : u 3 < criticalExponent n 3) (hv3 : v 3 < criticalExponent n 3)
    (hdisj : ∀ i, u i = 0 ∨ v i = 0) (hw : weight n u = weight n v)
    (hpure : ∃ i, u = Pi.single i (u i)) : u = v := by
  obtain ⟨i, hi⟩ := hpure
  have hwi : weight n u = u i * n i :=
    (congrArg (weight n) hi).trans (weight_single n i (u i))
  have finish : u i < criticalExponent n i → u = v := by
    intro hk
    exact hi.trans (pure_factorization_unique n hn (hw.symm.trans hwi) hk).symm
  by_cases hi1 : i = 1
  · subst i
    by_cases hk : u 1 < criticalExponent n 1
    · exact finish hk
    · have hup : 0 < u 1 := (criticalExponent_pos n hn 1).trans_le (by omega)
      have hv1 : v 1 = 0 := by rcases hdisj 1 with h | h <;> omega
      exact (pure_one_normal_plane_impossible n hn hpair (u 1) (by omega)
        v hv0 hv1 hv2 hv3 (hwi.symm.trans hw)).elim
  · apply finish
    fin_cases i
    · exact hu0
    · exact (hi1 rfl).elim
    · change u 2 < criticalExponent n 2
      rw [hu2]
      exact criticalExponent_pos n hn 2
    · exact hu3

/-- The pair-normal three-variable plane is weight-injective. Coordinate
one is deliberately unbounded; intrinsic minimality supplies the extra
rigidity needed beyond the usual undercritical-box lemma. -/
theorem normal_plane_weight_injective (n : Vector) (hn : ∀ i, 0 < n i)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (u v : Vector) (hu0 : u 0 < criticalExponent n 0)
    (hv0 : v 0 < criticalExponent n 0) (hu2 : u 2 = 0) (hv2 : v 2 = 0)
    (hu3 : u 3 < criticalExponent n 3) (hv3 : v 3 < criticalExponent n 3)
    (hw : weight n u = weight n v) : u = v := by
  let c := commonCoordinates u v
  let u' := u - c
  let v' := v - c
  have hu'0 : u' 0 < criticalExponent n 0 := (Nat.sub_le _ _).trans_lt hu0
  have hv'0 : v' 0 < criticalExponent n 0 := (Nat.sub_le _ _).trans_lt hv0
  have hu'2 : u' 2 = 0 := by simp [u', hu2]
  have hv'2 : v' 2 = 0 := by simp [v', hv2]
  have hu'3 : u' 3 < criticalExponent n 3 := (Nat.sub_le _ _).trans_lt hu3
  have hv'3 : v' 3 < criticalExponent n 3 := (Nat.sub_le _ _).trans_lt hv3
  have hdisj : ∀ i, u' i = 0 ∨ v' i = 0 := disjoint_remainders u v
  have hw' : weight n u' = weight n v' := equal_weight_remainders n u v hw
  have he : u' = v' := by
    rcases disjoint_three_variables_has_pure_side 2 u' v' hu'2 hv'2 hdisj with h | h
    · exact normal_plane_pure_side_eq n hn hpair u' v' hu'0 hv'0 hu'2 hv'2
        hu'3 hv'3 hdisj hw' h
    · exact (normal_plane_pure_side_eq n hn hpair v' u' hv'0 hu'0 hv'2 hu'2
        hv'3 hu'3 (fun i => (hdisj i).symm) hw'.symm h).symm
  calc
    u = c + u' := (common_add_left_remainder u v).symm
    _ = c + v' := congrArg (fun z => c + z) he
    _ = v := common_add_right_remainder u v

/-- Normalize the first member of the pure pair, preserving the other
two coordinates exactly. -/
noncomputable def normalize_pair_zero (n u : Vector) : Vector :=
  ![u 0 % criticalExponent n 0,
    u 1 + (u 0 / criticalExponent n 0) * criticalExponent n 1, u 2, u 3]

theorem normalize_pair_zero_weight (n : Vector)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (u : Vector) : weight n (normalize_pair_zero n u) = weight n u := by
  have hd := Nat.mod_add_div' (u 0) (criticalExponent n 0)
  simp only [normalize_pair_zero, split_weight_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [congrArg (fun z => (u 0 / criticalExponent n 0) * z) hpair,
    congrArg (fun z => z * n 0) hd]

/-- In every actual Apéry factorization for parameter n₂, the exponent
of variable three is strictly below its intrinsic critical coefficient. -/
theorem apery_three_bound (n : Vector) (hn : ∀ i, 0 < n i)
    (hpair : criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3)
    {d : ℕ} (hd : AperyMembership n (n 2) d) {u : Vector}
    (hu : weight n u = d) : u 3 < criticalExponent n 3 := by
  apply apery_coordinate_lt_of_critical_witness n hn 2 3
    (Pi.single 2 (criticalExponent n 2))
    ((weight_single n 2 _).trans hpair)
    (by simpa using criticalExponent_pos n hn 2) hd hu

/-- The exponent of variable three is the same in all genuine
factorizations of an actual Apéry degree for parameter n₂. -/
theorem apery_three_coordinate_unique (n : Vector) (hn : ∀ i, 0 < n i)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (hpair23 : criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3)
    {d : ℕ} (hd : AperyMembership n (n 2) d) {u v : Vector}
    (hu : weight n u = d) (hv : weight n v = d) : u 3 = v 3 := by
  have hu2 := apery_factorization_parameter_zero n hn 2 hd hu
  have hv2 := apery_factorization_parameter_zero n hn 2 hd hv
  have hu3 := apery_three_bound n hn hpair23 hd hu
  have hv3 := apery_three_bound n hn hpair23 hd hv
  have he := normal_plane_weight_injective n hn hpair01
    (normalize_pair_zero n u) (normalize_pair_zero n v)
    (by simpa [normalize_pair_zero] using Nat.mod_lt (u 0) (criticalExponent_pos n hn 0))
    (by simpa [normalize_pair_zero] using Nat.mod_lt (v 0) (criticalExponent_pos n hn 0))
    (by simpa [normalize_pair_zero] using hu2) (by simpa [normalize_pair_zero] using hv2)
    (by simpa [normalize_pair_zero] using hu3) (by simpa [normalize_pair_zero] using hv3)
    (by rw [normalize_pair_zero_weight n hpair01, normalize_pair_zero_weight n hpair01, hu, hv])
  simpa [normalize_pair_zero] using congrFun he 3

/-- Actual symmetry forces the third coordinate of every top Apéry
factorization to attain its intrinsic maximal possible value. -/
theorem apery_top_three_coordinate (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (hpair23 : criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3)
    {u : Vector} (hu : weight n u = actualFrobenius n hc + n 2) :
    u 3 = criticalExponent n 3 - 1 := by
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 2)
  have hbound := apery_three_bound n hn hpair23 htop hu
  have hk : criticalExponent n 3 - 1 < criticalExponent n 3 := by
    have hp := criticalExponent_pos n hn 3
    omega
  have hpure := subcritical_pure_mem_apery n hn 2 3 (by decide) _ hk
  have hm : Generated n (n 2) := by simpa using generated_mul_generator n (2 : Fin 4) 1
  obtain ⟨v, hv⟩ := (standardSymmetric_implies_aperyComplements n hc hgap hsym
    (hn 2) hm _ hpure).1
  have hsmall := apery_le_actualFrobenius_add n hc hpure
  let z : Vector := Pi.single 3 (criticalExponent n 3 - 1) + v
  have hz : weight n z = actualFrobenius n hc + n 2 := by
    rw [weight_add, weight_single, hv]
    omega
  have he := apery_three_coordinate_unique n hn hpair01 hpair23 htop hu hz
  have hz3 : z 3 = criticalExponent n 3 - 1 + v 3 := by simp [z]
  omega

/-- Pair membership embeds in the actual four-generator semigroup. -/
theorem generated_pair_lift (n : Vector) {d : ℕ}
    (hd : Generated ![n 0, n 1] d) : Generated n d := by
  obtain ⟨s, t, h⟩ := (generated_pair_iff (n 0) (n 1) d).mp hd
  exact ⟨![s, t, 0, 0], by simpa [split_weight_four] using h.symm⟩

/-- Remove the rigid final pure-pair coordinate from the actual top.
Every undercritical pure power in the first pair has a pair complement
to this genuine remainder. -/
theorem top_pair_remainder (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (hpair23 : criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3) :
    ∃ A : ℕ, Generated ![n 0, n 1] A ∧
      actualFrobenius n hc + n 2 = A + (criticalExponent n 3 - 1) * n 3 ∧
      ∀ i : Fin 4, i = 0 ∨ i = 1 → ∀ k, k < criticalExponent n i →
        ∃ B, Generated ![n 0, n 1] B ∧ A = k * n i + B := by
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 2)
  obtain ⟨u, hu⟩ := htop.1
  have hu2 := apery_factorization_parameter_zero n hn 2 htop hu
  have hu3 := apery_top_three_coordinate n hc hgap hn hsym hpair01 hpair23 hu
  let A := u 0 * n 0 + u 1 * n 1
  have hA : Generated ![n 0, n 1] A :=
    (generated_pair_iff _ _ _).mpr ⟨u 0, u 1, rfl⟩
  have hEq : actualFrobenius n hc + n 2 = A + (criticalExponent n 3 - 1) * n 3 := by
    rw [split_weight_four, hu2, hu3] at hu
    simpa only [A, zero_mul, add_zero] using hu.symm
  refine ⟨A, hA, hEq, ?_⟩
  intro i hi k hk
  have hi2 : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
  have hi3 : (3 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
  have hpure := subcritical_pure_mem_apery n hn 2 i hi2 k hk
  have hm : Generated n (n 2) := by simpa using generated_mul_generator n (2 : Fin 4) 1
  have hcomp := standardSymmetric_implies_aperyComplements n hc hgap hsym
    (hn 2) hm _ hpure
  obtain ⟨v, hv⟩ := hcomp.1
  have hv2 := apery_factorization_parameter_zero n hn 2 hcomp hv
  let z : Vector := Pi.single i k + v
  have hz : weight n z = actualFrobenius n hc + n 2 := by
    rw [weight_add, weight_single, hv]
    have hb := apery_le_actualFrobenius_add n hc hpure
    omega
  have hz3 := apery_top_three_coordinate n hc hgap hn hsym hpair01 hpair23 hz
  have hv3 : v 3 = criticalExponent n 3 - 1 := by
    simpa only [z, Pi.add_apply, Pi.single_eq_of_ne hi3, zero_add] using hz3
  let B := v 0 * n 0 + v 1 * n 1
  refine ⟨B, (generated_pair_iff _ _ _).mpr ⟨v 0, v 1, rfl⟩, ?_⟩
  have hvw := split_weight_four n v
  rw [hv2, hv3] at hvw
  have hzw := hz
  rw [weight_add, weight_single, hvw] at hzw
  change k * n i + (v 0 * n 0 + v 1 * n 1 + 0 * n 2 +
    (criticalExponent n 3 - 1) * n 3) = actualFrobenius n hc + n 2 at hzw
  dsimp [B]
  omega

/-- The actual three-generator enlargement used to recover a gluing
coefficient. No symmetry or cofiniteness of this enlargement is assumed. -/
def augmentedPair (n : Vector) (e : ℕ) : Fin 3 → ℕ := ![e, n 0, n 1]

theorem generated_augmentedPair_iff (n : Vector) (e d : ℕ) :
    Generated (augmentedPair n e) d ↔
      ∃ r A : ℕ, Generated ![n 0, n 1] A ∧ d = r * e + A := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u 0, u 1 * n 0 + u 2 * n 1,
      (generated_pair_iff _ _ _).mpr ⟨u 1, u 2, rfl⟩, ?_⟩
    simpa [weight, augmentedPair, Fin.sum_univ_succ, add_assoc] using hu.symm
  · rintro ⟨r, A, hA, h⟩
    obtain ⟨s, t, hA⟩ := (generated_pair_iff _ _ _).mp hA
    exact ⟨![r, s, t], by simpa [weight, augmentedPair, Fin.sum_univ_succ, hA,
      add_assoc] using h.symm⟩

theorem generated_pair_into_augmented (n : Vector) (e : ℕ) {d : ℕ}
    (hd : Generated ![n 0, n 1] d) : Generated (augmentedPair n e) d :=
  (generated_augmentedPair_iff n e d).mpr ⟨0, d, hd, by simp⟩

/-- The standard two-generator conductor statement, applied to genuine
nonnegative pair expressions. -/
theorem generated_pair_above_frobenius (c f q : ℕ) (hc : 1 < c) (hf : 1 < f)
    (hcop : Nat.Coprime c f) (hq : c * f - c - f < q) : Generated ![c, f] q := by
  have h := (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop hc hf)).2 q hq
  obtain ⟨s, t, hst⟩ := (AddSubmonoid.mem_closure_pair c f q).mp h
  apply (generated_pair_iff c f q).mpr
  exact ⟨s, t, by simpa [smul_eq_mul] using hst.symm⟩

/-- Removing one copy of the pair gcd from the top remainder would place
the original top minus its parameter in the original semigroup. The
two-generator conductor theorem proves this contradiction explicitly. -/
theorem pair_remainder_mem_augmented_apery (n : Vector) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (e c f A : ℕ) (hc2 : 1 < c) (hf2 : 1 < f) (hcop : Nat.Coprime c f)
    (hn2 : n 2 = c * e) (hn3 : n 3 = f * e)
    (hA : Generated ![n 0, n 1] A)
    (hEq : actualFrobenius n hc + n 2 = A + (c - 1) * n 3) :
    AperyMembership (augmentedPair n e) e A := by
  refine ⟨generated_pair_into_augmented n e hA, ?_⟩
  rintro ⟨heA, hminus⟩
  obtain ⟨r, B, hB, hBm⟩ := (generated_augmentedPair_iff n e (A - e)).mp hminus
  have hAeq : A = B + (r + 1) * e := by nlinarith [Nat.sub_add_cancel heA]
  let q := c * f - c - f + (r + 1)
  have hq : Generated ![c, f] q :=
    generated_pair_above_frobenius c f q hc2 hf2 hcop (by dsimp [q]; omega)
  have hsum : c + f ≤ c * f := Nat.add_le_mul hc2 hf2
  have hcf : (c * f - c - f) + c + f = c * f := by omega
  have hpred : (c - 1) * f + f = c * f := by
    nlinarith [congrArg (fun z => z * f) (Nat.sub_add_cancel (show 1 ≤ c by omega))]
  have hqsum : q + c = (c - 1) * f + (r + 1) := by dsimp [q]; omega
  have hdegree : B + q * e + n 2 = actualFrobenius n hc + n 2 := by
    rw [hn2, hn3] at hEq
    rw [hn2]
    nlinarith [congrArg (fun z => z * e) hqsum]
  obtain ⟨s, t, hst⟩ := (generated_pair_iff c f q).mp hq
  have hright : Generated n (q * e) := by
    refine ⟨Pi.single 2 s + Pi.single 3 t, ?_⟩
    rw [weight_add, weight_single, weight_single, hn2, hn3, hst]
    ring
  have hgen : Generated n (B + q * e) := generated_add (generated_pair_lift n hB) hright
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 2)
  apply htop.2
  refine ⟨by omega, ?_⟩
  have heq : actualFrobenius n hc + n 2 - n 2 = B + q * e := by omega
  rw [heq]
  exact hgen

/-- The actual top remainder protects every subcritical pure first-pair
power against the newly adjoined gcd parameter. -/
theorem subcritical_pair_mem_augmented_apery (n : Vector) (e A : ℕ)
    (hA : AperyMembership (augmentedPair n e) e A) (i : Fin 4)
    (hi : i = 0 ∨ i = 1) (k : ℕ)
    (hcomp : ∃ B, Generated ![n 0, n 1] B ∧ A = k * n i + B) :
    AperyMembership (augmentedPair n e) e (k * n i) := by
  have hgen : Generated (augmentedPair n e) (k * n i) := by
    rcases hi with rfl | rfl
    · simpa [augmentedPair] using generated_mul_generator (augmentedPair n e) (1 : Fin 3) k
    · simpa [augmentedPair] using generated_mul_generator (augmentedPair n e) (2 : Fin 3) k
  obtain ⟨B, hB, hAB⟩ := hcomp
  exact apery_of_generated_semigroupLe (augmentedPair n e) hA hgen
    ⟨B, generated_pair_into_augmented n e hB, hAB⟩

/-- Parameter-freeness of actual Apéry factorizations in any finite
number of variables, needed for the genuine three-generator enlargement. -/
theorem actual_apery_parameter_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (p : ι) {d : ℕ} (hd : AperyMembership n (n p) d)
    {u : ι → ℕ} (hu : weight n u = d) : u p = 0 := by
  by_contra h
  have hp : 1 ≤ u p := by omega
  let r := u - Pi.single p 1
  have he := congrArg (weight n) (single_add_sub_eq u p 1 hp)
  rw [weight_add, weight_single, one_mul, hu] at he
  change n p + weight n r = d at he
  apply hd.2
  exact ⟨by omega, r, by omega⟩

/-- The first intrinsic critical coefficient is preserved after adjoining
the pair gcd, as proved from actual Apéry protection of all smaller powers. -/
theorem criticalExponent_augmented_one (n : Vector) (hn : ∀ i, 0 < n i)
    (e : ℕ) (he : 0 < e)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (hap : ∀ k, k < criticalExponent n 0 →
      AperyMembership (augmentedPair n e) e (k * n 0)) :
    criticalExponent (augmentedPair n e) 1 = criticalExponent n 0 := by
  let m := augmentedPair n e
  have hm : ∀ i, 0 < m i := by
    intro i
    fin_cases i
    · exact he
    · exact hn 0
    · exact hn 1
  have hle : criticalExponent m 1 ≤ criticalExponent n 0 := by
    apply criticalExponent_le
    refine ⟨criticalExponent_pos n hn 0, ![0, 0, criticalExponent n 1], by simp, ?_⟩
    simpa [m, augmentedPair, weight, Fin.sum_univ_succ] using hpair.symm
  have hge : criticalExponent n 0 ≤ criticalExponent m 1 := by
    by_contra hnot
    have hlt : criticalExponent m 1 < criticalExponent n 0 := by omega
    obtain ⟨u, hu1, huw⟩ := criticalExponent_witness m hm (1 : Fin 3)
    have hu0 := actual_apery_parameter_zero m 0 (hap _ hlt) huw
    have hold : weight n ![0, u 2, 0, 0] = criticalExponent m 1 * n 0 := by
      simpa [m, augmentedPair, weight, Fin.sum_univ_succ, hu0, hu1] using huw
    have hmin : criticalExponent n 0 ≤ criticalExponent m 1 :=
      criticalExponent_le ⟨criticalExponent_pos m hm 1, ![0, u 2, 0, 0], by simp, hold⟩
    omega
  exact Nat.le_antisymm hle hge

/-- Actual symmetry and the two intrinsic mutual pairs put the gcd of
the second pair in the normalized semigroup of the first pair. -/
theorem second_gcd_in_first_normalized_pair (n : Vector) (hc : CofiniteGenerated n)
    (hn : ∀ i, 0 < n i) (hminimal : MinimalGenerators n)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (hpair23 : criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3) :
    Generated ![criticalExponent n 1, criticalExponent n 0] (Nat.gcd (n 2) (n 3)) := by
  let e := Nat.gcd (n 2) (n 3)
  have he : 0 < e := Nat.gcd_pos_of_pos_left (n 3) (hn 2)
  have hgap : ∃ g, ¬ Generated n g := ⟨1, one_not_generated n hn hminimal⟩
  have hnorm := critical_pure_relation_normalization n hn
    (by decide : (2 : Fin 4) ≠ 3) (criticalExponent n 3) hpair23
  have hcop := (critical_pure_relation_coprime n hn
    (by decide : (2 : Fin 4) ≠ 3) (criticalExponent n 3) hpair23).symm
  obtain ⟨A, hA, hEq, hcomp⟩ := top_pair_remainder n hc hgap hn hsym hpair01 hpair23
  have hAp : AperyMembership (augmentedPair n e) e A :=
    pair_remainder_mem_augmented_apery n hc hgap hn e
      (criticalExponent n 3) (criticalExponent n 2) A
      (by have := two_le_criticalExponent n hn hminimal (3 : Fin 4); omega)
      (by have := two_le_criticalExponent n hn hminimal (2 : Fin 4); omega)
      hcop hnorm.1 hnorm.2 hA hEq
  have hpres : criticalExponent (augmentedPair n e) 1 = criticalExponent n 0 :=
    criticalExponent_augmented_one n hn e he hpair01 (fun k hk =>
      subcritical_pair_mem_augmented_apery n e A hAp 0 (Or.inl rfl) k
        (hcomp 0 (Or.inl rfl) k hk))
  let m := augmentedPair n e
  have hm : ∀ i, 0 < m i := by
    intro i
    fin_cases i
    · exact he
    · exact hn 0
    · exact hn 1
  have hrel : criticalExponent m 1 * m 1 = criticalExponent n 1 * m 2 := by
    rw [hpres]
    exact hpair01
  have h := pure_critical_pair_generator_membership m hm
    (by decide : (1 : Fin 3) ≠ 2) (criticalExponent n 1) hrel (0 : Fin 3)
  rw [hpres] at h
  exact h

/-- Swap the two actual pairs. -/
noncomputable def blockSwap : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![2, 3, 0, 1] (by decide)

@[simp] theorem blockSwap_zero : blockSwap 0 = 2 := rfl
@[simp] theorem blockSwap_one : blockSwap 1 = 3 := rfl
@[simp] theorem blockSwap_two : blockSwap 2 = 0 := rfl
@[simp] theorem blockSwap_three : blockSwap 3 = 1 := rfl

theorem first_gcd_in_second_normalized_pair (n : Vector) (hc : CofiniteGenerated n)
    (hn : ∀ i, 0 < n i) (hminimal : MinimalGenerators n)
    (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (hpair23 : criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3) :
    Generated ![criticalExponent n 3, criticalExponent n 2] (Nat.gcd (n 0) (n 1)) := by
  have h := second_gcd_in_first_normalized_pair (fun i => n (blockSwap i))
    (E4.cofinite_reindex blockSwap n hc) (fun i => hn (blockSwap i))
    (minimalGenerators_reindex blockSwap n hminimal)
    (standardSymmetric_reindex blockSwap n hc hsym)
    (by simpa only [criticalExponent_reindex, blockSwap_zero, blockSwap_one] using hpair23)
    (by simpa only [criticalExponent_reindex, blockSwap_two, blockSwap_three] using hpair01)
  simpa only [criticalExponent_reindex, blockSwap_zero, blockSwap_one,
    blockSwap_two, blockSwap_three] using h

/-- A common divisor of all generator weights divides every actual
generated degree. -/
theorem divisor_of_generated (n : Vector) (g : ℕ) (hg : ∀ i, g ∣ n i)
    {d : ℕ} (hd : Generated n d) : g ∣ d := by
  obtain ⟨u, hu⟩ := hd
  rw [← hu, weight]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (hg i) (u i))

/-- Cofiniteness forces the gcds of the two disjoint pairs to be coprime.
Two consecutive actual generated degrees suffice. -/
theorem pair_gcds_coprime (n : Vector) (hc : CofiniteGenerated n) :
    Nat.Coprime (Nat.gcd (n 0) (n 1)) (Nat.gcd (n 2) (n 3)) := by
  let d := Nat.gcd (n 0) (n 1)
  let e := Nat.gcd (n 2) (n 3)
  let g := Nat.gcd d e
  have hg : ∀ i, g ∣ n i := by
    intro i
    fin_cases i
    · exact dvd_trans (Nat.gcd_dvd_left d e) (Nat.gcd_dvd_left (n 0) (n 1))
    · exact dvd_trans (Nat.gcd_dvd_left d e) (Nat.gcd_dvd_right (n 0) (n 1))
    · exact dvd_trans (Nat.gcd_dvd_right d e) (Nat.gcd_dvd_left (n 2) (n 3))
    · exact dvd_trans (Nat.gcd_dvd_right d e) (Nat.gcd_dvd_right (n 2) (n 3))
  let F := actualFrobenius n hc
  have hx : g ∣ F + 1 := divisor_of_generated n g hg
    (generated_of_actualFrobenius_lt n hc (by dsimp [F]; omega))
  have hy : g ∣ F + 2 := divisor_of_generated n g hg
    (generated_of_actualFrobenius_lt n hc (by dsimp [F]; omega))
  have hone : g ∣ 1 := by
    have hsub := Nat.dvd_sub hy hx
    have heq : F + 2 - (F + 1) = 1 := by omega
    rw [heq] at hsub
    exact hsub
  exact Nat.dvd_one.mp hone

/-- A symmetric minimally four-generated numerical semigroup with two
mutual intrinsic pure critical pairs has a genuine regular three-equation
presentation of its entire toric kernel. The necessary arithmetic gluing
data have all been derived from the actual semigroup assumptions above. -/
theorem dual_pure_pair_completeIntersection (K : Type*) [Field K]
    (n : Vector) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hpair01 : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (hpair23 : criticalExponent n 2 * n 2 = criticalExponent n 3 * n 3) :
    HasCompleteIntersectionPresentation (K := K) n := by
  let d := Nat.gcd (n 0) (n 1)
  let e := Nat.gcd (n 2) (n 3)
  obtain ⟨l₀, l₁, hl⟩ := (generated_pair_iff _ _ _).mp
    (second_gcd_in_first_normalized_pair n hc hn hminimal hsym hpair01 hpair23)
  obtain ⟨r₀, r₁, hr⟩ := (generated_pair_iff _ _ _).mp
    (first_gcd_in_second_normalized_pair n hc hn hminimal hsym hpair01 hpair23)
  let D : PurePair.GluingData := {
    a := criticalExponent n 1
    b := criticalExponent n 0
    c := criticalExponent n 3
    f := criticalExponent n 2
    d := d
    e := e
    l₀ := l₀
    l₁ := l₁
    r₀ := r₀
    r₁ := r₁
    ha := criticalExponent_pos n hn 1
    hb := criticalExponent_pos n hn 0
    hc := criticalExponent_pos n hn 3
    hf := criticalExponent_pos n hn 2
    hd := Nat.gcd_pos_of_pos_left (n 1) (hn 0)
    he := Nat.gcd_pos_of_pos_left (n 3) (hn 2)
    hab := (critical_pure_relation_coprime n hn (by decide : (0 : Fin 4) ≠ 1)
      (criticalExponent n 1) hpair01).symm
    hcf := (critical_pure_relation_coprime n hn (by decide : (2 : Fin 4) ≠ 3)
      (criticalExponent n 3) hpair23).symm
    hde := pair_gcds_coprime n hc
    hl := hl.symm
    hr := hr.symm }
  have hnorm01 := critical_pure_relation_normalization n hn
    (by decide : (0 : Fin 4) ≠ 1) (criticalExponent n 1) hpair01
  have hnorm23 := critical_pure_relation_normalization n hn
    (by decide : (2 : Fin 4) ≠ 3) (criticalExponent n 3) hpair23
  have hgenerators : PurePair.generators D = n := by
    funext i
    fin_cases i
    · change d * criticalExponent n 1 = n 0
      simpa [d, mul_comm] using hnorm01.1.symm
    · change d * criticalExponent n 0 = n 1
      simpa [d, mul_comm] using hnorm01.2.symm
    · change e * criticalExponent n 3 = n 2
      simpa [e, mul_comm] using hnorm23.1.symm
    · change e * criticalExponent n 2 = n 3
      simpa [e, mul_comm] using hnorm23.2.symm
  have hci := PurePair.gluing_completeIntersection K D
  rw [hgenerators] at hci
  exact hci

end E4.Classification.DualPurePair
