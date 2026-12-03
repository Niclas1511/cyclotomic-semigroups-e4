module

public import CyclotomicE4.BresinskyProof.E4.Classification.SubcriticalWitnesses

/-!
# A one-sided pure critical relation yields a mutual critical pair

Choose a pure critical relation with minimal target degree. If no mutual
pair existed, its target witness would be mixed, producing a full critical
row. The absence of a common variable for every actual witness family then
forces a reciprocal pure row and hence a mutual pair. Symmetry enters only
when deriving this absence from the genuine non-CI hypothesis.
-/

@[expose] public section
namespace E4.Classification.OneSidedPurePair

open Cyclotomic Cyclotomic.Stretched

set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

/-- No two distinct intrinsic critical degrees agree. -/
def NoMutualCriticalPair (n : Fin 4 → ℕ) : Prop :=
  ∀ i j, i ≠ j → criticalExponent n i * n i ≠ criticalExponent n j * n j

/-- Every one-sided pure target has no larger critical degree. -/
theorem pure_target_exponent_le (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    {i j : Fin 4} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) : criticalExponent n j ≤ k := by
  have hk : 0 < k := by
    have hp := Nat.mul_pos (criticalExponent_pos n hn i) (hn i)
    nlinarith only [hrel, hp]
  apply criticalExponent_le
  exact ⟨hk, Pi.single i (criticalExponent n i), by simp [Pi.single_eq_of_ne hij.symm],
    (weight_single n i _).trans hrel⟩

theorem pure_target_degree_lt_of_noMutual (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hno : NoMutualCriticalPair n)
    {i j : Fin 4} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) :
    criticalExponent n j * n j < criticalExponent n i * n i := by
  have hle := Nat.mul_le_mul_right (n j) (pure_target_exponent_le n hn hij k hrel)
  have hne := hno i j hij
  omega

/-- The finite row calculation needed at the minimal target. -/
theorem two_zeros_two_positive :
    ∀ mask : Fin 4 → Bool, mask 0 = false → mask 1 = false →
      2 ≤ (Finset.univ.filter (fun i => mask i = true)).card →
      mask 2 = true ∧ mask 3 = true := by decide

/-- A full right side and a mixed target row force a mutual pair in any
actual family with no common full-row variable. -/
theorem full_row_forces_mutual (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (w : Fin 4 → Fin 4 → ℕ) (hself : ∀ i, w i i = 0)
    (hw : ∀ i, weight n (w i) = criticalExponent n i * n i)
    (hcommon : ∀ p, ∃ i, i ≠ p ∧ w i p = 0)
    (h01 : 0 < w 0 1) (h02 : 0 < w 0 2) (h03 : 0 < w 0 3)
    (h12 : 0 < w 1 2) (h13 : 0 < w 1 3) :
    ∃ i j : Fin 4, i ≠ j ∧ criticalExponent n i * n i = criticalExponent n j * n j := by
  have hz32 : w 3 2 = 0 := by
    obtain ⟨i, hi, hz⟩ := hcommon 2
    fin_cases i
    · exact ((Nat.ne_of_gt h02) hz).elim
    · exact ((Nat.ne_of_gt h12) hz).elim
    · exact (hi rfl).elim
    · exact hz
  have hz23 : w 2 3 = 0 := by
    obtain ⟨i, hi, hz⟩ := hcommon 3
    fin_cases i
    · exact ((Nat.ne_of_gt h03) hz).elim
    · exact ((Nat.ne_of_gt h13) hz).elim
    · exact hz
    · exact (hi rfl).elim
  have finish : ∀ i : Fin 4, i ≠ 0 → 0 < w 0 i →
      (∀ j, j ≠ 0 → w i j = 0) →
      ∃ a b : Fin 4, a ≠ b ∧ criticalExponent n a * n a = criticalExponent n b * n b := by
    intro i hi hpos hz
    have hpure : w i = Pi.single 0 (w i 0) := by
      funext j
      by_cases hj : j = 0
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj, hz j hj]
    have hpw : criticalExponent n i * n i = w i 0 * n 0 := by
      have h := hw i
      rw [hpure, weight_single] at h
      simpa only [Pi.single_eq_same] using h.symm
    have hc0 := pure_target_exponent_le n hn hi (w i 0) hpw
    have hforced := reciprocal_critical_witnesses_force_pure_pair n hn hi
      (w i) (w 0) (hself i) (hw i) (hw 0) hc0 hpos
    refine ⟨i, 0, hi, ?_⟩
    calc
      criticalExponent n i * n i = weight n (w i) := (hw i).symm
      _ = criticalExponent n 0 * n 0 := by rw [hforced.1, weight_single]
  obtain ⟨i, hi, hz⟩ := hcommon 1
  fin_cases i
  · exact ((Nat.ne_of_gt h01) hz).elim
  · exact (hi rfl).elim
  · apply finish 2 (by decide) h02
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact hz
    · exact hself 2
    · exact hz23
  · apply finish 3 (by decide) h03
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact hz
    · exact hz32
    · exact hself 3

/-- A one-sided pure relation whose target degree is minimal among pure
relations contradicts the absence of all mutual pairs. -/
theorem minimal_target_impossible (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (hno : NoMutualCriticalPair n) (hfamilies : AllCriticalFamiliesNoCommon n)
    (k : ℕ) (hrel : criticalExponent n 0 * n 0 = k * n 1)
    (hmin : ∀ a b : Fin 4, a ≠ b → ∀ r,
      criticalExponent n a * n a = r * n b →
      criticalExponent n 1 * n 1 ≤ criticalExponent n b * n b) : False := by
  let v := criticalWitness n hn 1
  have hv1 : v 1 = 0 := criticalWitness_self n hn 1
  have hvw : weight n v = criticalExponent n 1 * n 1 := criticalWitness_weight n hn 1
  have hkle : criticalExponent n 1 ≤ k := pure_target_exponent_le n hn (by decide) k hrel
  have hklt : criticalExponent n 1 < k := by
    have hneq := hno 0 1 (by decide)
    by_contra h
    have heq : k = criticalExponent n 1 := by omega
    exact hneq (by simpa only [heq] using hrel)
  have hv0 : v 0 = 0 := by
    by_contra hnot
    let u : Fin 4 → ℕ := Pi.single 1 k
    have huw : weight n u = criticalExponent n 0 * n 0 := by
      simpa [u, weight_single] using hrel.symm
    have hp := reciprocal_critical_witnesses_force_pure_pair n hn (by decide : (0 : Fin 4) ≠ 1)
      u v (by simp [u]) huw hvw (by simpa [u] using hkle) (by omega)
    have h := congrFun hp.1 1
    simp [u] at h
    omega
  have hvne : v ≠ 0 := by
    intro hzero
    have hp := Nat.mul_pos (criticalExponent_pos n hn 1) (hn 1)
    rw [hzero, weight_zero] at hvw
    omega
  have htwo : CriticalKernel.TwoPositive v := by
    rcases CriticalKernel.pure_or_twoPositive v hvne with ⟨j, hj, hpure⟩ | ht
    · have hj1 : (1 : Fin 4) ≠ j := by intro h; subst j; omega
      have hpw := congrArg (weight n) hpure
      rw [weight_single] at hpw
      have hrelation := hvw.symm.trans hpw
      have hless := pure_target_degree_lt_of_noMutual n hn hno hj1 (v j) hrelation
      have hmore := hmin 1 j hj1 (v j) hrelation
      omega
    · exact ht
  have hv23 : 0 < v 2 ∧ 0 < v 3 := by
    simpa [CriticalKernel.TwoPositive, CriticalKernel.positiveSupport] using
      two_zeros_two_positive (fun j => decide (0 < v j))
        (by simp [hv0]) (by simp [hv1])
        (by simpa [CriticalKernel.TwoPositive, CriticalKernel.positiveSupport] using htwo)
  let u : Fin 4 → ℕ := Pi.single 1 (k - criticalExponent n 1) + v
  have hu0 : u 0 = 0 := by simp [u, hv0]
  have hu1 : 0 < u 1 := by simp [u, hv1]; omega
  have hu2 : 0 < u 2 := by simpa [u] using hv23.1
  have hu3 : 0 < u 3 := by simpa [u] using hv23.2
  have huw : weight n u = criticalExponent n 0 * n 0 := by
    rw [weight_add, weight_single, hvw]
    nlinarith [congrArg (fun z => z * n 1) (Nat.sub_add_cancel hkle)]
  let w := Function.update (Function.update (criticalWitness n hn) 0 u) 1 v
  have hwself : ∀ i, w i i = 0 := by
    intro i
    fin_cases i <;> simp [w, hu0, hv1, criticalWitness_self]
  have hww : ∀ i, weight n (w i) = criticalExponent n i * n i := by
    intro i
    fin_cases i
    · simpa [w] using huw
    · simpa [w] using hvw
    · simpa [w] using criticalWitness_weight n hn 2
    · simpa [w] using criticalWitness_weight n hn 3
  obtain ⟨a, b, hab, heq⟩ := full_row_forces_mutual n hn w hwself hww
    (hfamilies w hwself hww)
    (by simpa [w] using hu1) (by simpa [w] using hu2) (by simpa [w] using hu3)
    (by simpa [w] using hv23.1) (by simpa [w] using hv23.2)
  exact hno a b hab heq

/-- Actual renaming for two distinct generator indices. -/
theorem permutation_first_two : ∀ i j : Fin 4, i ≠ j →
    ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = j := by decide

/-- In four variables, a one-sided pure critical relation forces some
mutual pure critical pair whenever every actual witness family lacks a
common full-row variable. The chosen mutual pair need not be the input pair. -/
theorem one_sided_implies_mutual_of_noCommon (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hfamilies : AllCriticalFamiliesNoCommon n)
    {i j : Fin 4} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) :
    ∃ a b : Fin 4, a ≠ b ∧ criticalExponent n a * n a = criticalExponent n b * n b := by
  classical
  by_contra hnot
  have hno : NoMutualCriticalPair n := by
    intro a b hab heq
    exact hnot ⟨a, b, hab, heq⟩
  have hex : ∃ d : ℕ, ∃ a b : Fin 4, ∃ r : ℕ,
      a ≠ b ∧ criticalExponent n a * n a = r * n b ∧
      criticalExponent n b * n b = d :=
    ⟨criticalExponent n j * n j, i, j, k, hij, hrel, rfl⟩
  obtain ⟨a, b, r, hab, har, hdb⟩ := Nat.find_spec hex
  obtain ⟨e, he0, he1⟩ := permutation_first_two a b hab
  let m := fun z => n (e z)
  have hm : ∀ z, 0 < m z := fun z => hn (e z)
  have hno' : NoMutualCriticalPair m := by
    intro A B hAB
    simpa only [m, criticalExponent_reindex] using hno (e A) (e B) (e.injective.ne hAB)
  have hrel' : criticalExponent m 0 * m 0 = r * m 1 := by
    simpa only [m, criticalExponent_reindex, he0, he1] using har
  have hmin : ∀ A B : Fin 4, A ≠ B → ∀ s,
      criticalExponent m A * m A = s * m B →
      criticalExponent m 1 * m 1 ≤ criticalExponent m B * m B := by
    intro A B hAB s hrelation
    have hrelation' : criticalExponent n (e A) * n (e A) = s * n (e B) := by
      simpa only [m, criticalExponent_reindex] using hrelation
    have hle := Nat.find_min' hex
      ⟨e A, e B, s, e.injective.ne hAB, hrelation', rfl⟩
    simpa only [m, criticalExponent_reindex, he1, hdb] using hle
  exact minimal_target_impossible m hm hno'
    (allCriticalFamiliesNoCommon_reindex e n hfamilies) r hrel' hmin

/-- The genuinely intrinsic symmetric non-CI reduction. One-sided pure
criticality is sufficient; a mutual critical pair is derived, never assumed. -/
theorem one_sided_implies_mutual_of_symmetric_nonCI (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hnotCI : ¬ HasCompleteIntersectionPresentation (K := K) n)
    {i j : Fin 4} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) :
    ∃ a b : Fin 4, a ≠ b ∧ criticalExponent n a * n a = criticalExponent n b * n b :=
  one_sided_implies_mutual_of_noCommon n hn
    (noCommonVariable_of_nonCI K n hc hn hminimal hsym hnotCI) hij k hrel

end E4.Classification.OneSidedPurePair
