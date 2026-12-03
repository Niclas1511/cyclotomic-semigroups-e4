module

public import CyclotomicE4.BresinskyProof.E4.Classification.ExponentSplits

/-!
# Exact Apéry corners for intrinsic Bresinsky critical rows

Bresinsky, Theorem 3, p. 213. These are actual Apéry statements, derived
from symmetry and intrinsic critical exponents. Neither the fifth binomial
nor a presentation ideal is an input.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

theorem canonical_top_three_exists (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b) :
    ∃ d : ℕ, (criticalExponent n 0 - 1) * n 0 +
      (criticalExponent n 1 - 1) * n 1 + d * n 2 = actualFrobenius n hc + n 3 := by
  let e := (splitRotation.trans splitRotation).trans splitRotation
  have hr : BresinskyCriticalRows (fun i => n (e i))
      (fun i => a (e i)) (fun i => b (e i)) := by
    simpa only [e, Equiv.trans_apply] using hrows.rotate.rotate.rotate
  obtain ⟨v, hvw, hv0, _, hv1, hv2⟩ := cycle_top_normal_exists
    (fun i => n (e i)) (fun i => a (e i)) (fun i => b (e i))
    (E4.cofinite_reindex e n hc)
    (by simpa only [E4.generated_reindex] using hgap)
    (fun i => hn (e i)) (fun i => ha (e i)) (fun i => hb (e i))
    (standardSymmetric_reindex e n hc hsym) hr
  rw [criticalExponent_reindex e n 1] at hv1
  rw [criticalExponent_reindex e n 2] at hv2
  simp only [e, Equiv.trans_apply, splitRotation_zero,
    splitRotation_one, splitRotation_two, splitRotation_three] at hv1 hv2
  rw [split_weight_four, hv0, hv1, hv2, actualFrobenius_reindex e n hc] at hvw
  simp only [e, Equiv.trans_apply, splitRotation_zero, splitRotation_one,
    splitRotation_two, splitRotation_three, zero_mul, zero_add] at hvw
  exact ⟨v 3, hvw⟩

theorem canonical_top_weight_zero (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (ha3 : a 3 < criticalExponent n 3) :
    weight n ![0, criticalExponent n 1 - 1, criticalExponent n 2 - 1, a 3 - 1] =
      actualFrobenius n hc + n 0 := by
  obtain ⟨d, hd⟩ := canonical_top_three_exists n a b hc hgap hn ha hb hsym hrows
  let z : Fin 4 → ℕ := ![0, criticalExponent n 1 - 1, d + b 2, a 3 - 1]
  have hc0 := criticalExponent_pos n hn 0
  have ha3pos := ha 3
  have hcmul : (criticalExponent n 0 - 1) * n 0 + n 0 =
      criticalExponent n 0 * n 0 := by
    nlinarith only [Nat.sub_add_cancel (show 1 ≤ criticalExponent n 0 by omega)]
  have hamul : (a 3 - 1) * n 3 + n 3 = a 3 * n 3 := by
    nlinarith only [Nat.sub_add_cancel (show 1 ≤ a 3 by omega)]
  have hzw : weight n z = actualFrobenius n hc + n 0 := by
    simp only [split_weight_four, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, zero_add]
    nlinarith only [hd, hrows.1, hcmul, hamul]
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 0)
  have hactive := cycle_apery_active_bounds n a b hn ha hb hrows htop hzw
  have hzb : ∀ i, z i < criticalExponent n i := by
    intro i
    fin_cases i
    · simpa [z] using hc0
    · exact hactive.1
    · exact hactive.2
    · change a 3 - 1 < criticalExponent n 3
      omega
  obtain ⟨v, hvw, hv0, hvb, _, hv2⟩ :=
    cycle_top_normal_exists n a b hc hgap hn ha hb hsym hrows
  have heq := undercritical_box_weight_injective n hn 0 z v
    (by simp [z]) hv0 hzb hvb (hzw.trans hvw.symm)
  have hz2 : d + b 2 = criticalExponent n 2 - 1 := by
    exact (congrFun heq 2).trans hv2
  have hzeq : z = ![0, criticalExponent n 1 - 1,
      criticalExponent n 2 - 1, a 3 - 1] := by
    simp only [z, hz2]
  simpa only [hzeq] using hzw

theorem canonical_box_mem_apery_zero_core (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (ha3 : a 3 < criticalExponent n 3) (u : Fin 4 → ℕ)
    (hu0 : u 0 = 0) (hu1 : u 1 < criticalExponent n 1)
    (hu2 : u 2 < criticalExponent n 2) (hu3 : u 3 < a 3) :
    AperyMembership n (n 0) (weight n u) := by
  let v : Fin 4 → ℕ :=
    ![0, criticalExponent n 1 - 1, criticalExponent n 2 - 1, a 3 - 1]
  have hvw := canonical_top_weight_zero n a b hc hgap hn ha hb hsym hrows ha3
  have htop : AperyMembership n (n 0) (weight n v) := by
    rw [hvw]
    exact actualFrobenius_add_mem_apery n hc hgap (hn 0)
  have huv : u ≤ v := by
    intro i
    fin_cases i
    · change u 0 ≤ 0
      omega
    · change u 1 ≤ criticalExponent n 1 - 1
      omega
    · change u 2 ≤ criticalExponent n 2 - 1
      omega
    · change u 3 ≤ a 3 - 1
      omega
  let r := v - u
  have hdecomp : u + r = v := by
    funext i
    exact Nat.add_sub_of_le (huv i)
  have hw := congrArg (weight n) hdecomp
  rw [weight_add] at hw
  apply apery_of_generated_semigroupLe n htop ⟨u, rfl⟩
  exact ⟨weight n r, ⟨r, rfl⟩, hw.symm⟩

theorem canonical_box_mem_apery_zero (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (haBound : ∀ i, a i < criticalExponent n i)
    (_hbBound : ∀ i, b i < criticalExponent n i) (u : Fin 4 → ℕ)
    (hu0 : u 0 = 0) (hu1 : u 1 < criticalExponent n 1)
    (hu2 : u 2 < criticalExponent n 2) (hu3 : u 3 < a 3) :
    AperyMembership n (n 0) (weight n u) :=
  canonical_box_mem_apery_zero_core n a b hc
    ⟨1, one_not_generated n hn hminimal⟩ hn ha hb hsym hrows (haBound 3) u hu0 hu1 hu2 hu3

theorem canonical_box_mem_apery_reindexed (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (e : Equiv.Perm (Fin 4))
    (hrows : BresinskyCriticalRows (fun i => n (e i))
      (fun i => a (e i)) (fun i => b (e i)))
    (haBound : ∀ i, a i < criticalExponent n i) (u : Fin 4 → ℕ)
    (hu0 : u (e 0) = 0) (hu1 : u (e 1) < criticalExponent n (e 1))
    (hu2 : u (e 2) < criticalExponent n (e 2)) (hu3 : u (e 3) < a (e 3)) :
    AperyMembership n (n (e 0)) (weight n u) := by
  have hgap : ∃ g, ¬ Generated (fun i => n (e i)) g := by
    simpa only [E4.generated_reindex] using
      (show ∃ g, ¬ Generated n g from ⟨1, one_not_generated n hn hminimal⟩)
  have h := canonical_box_mem_apery_zero_core (fun i => n (e i))
    (fun i => a (e i)) (fun i => b (e i)) (E4.cofinite_reindex e n hc) hgap
    (fun i => hn (e i)) (fun i => ha (e i)) (fun i => hb (e i))
    (standardSymmetric_reindex e n hc hsym) hrows
    (by simpa only [criticalExponent_reindex] using haBound (e 3))
    (fun i => u (e i)) hu0
    (by simpa only [criticalExponent_reindex] using hu1)
    (by simpa only [criticalExponent_reindex] using hu2) hu3
  have hw : weight (fun i => n (e i)) (fun i => u (e i)) = weight n u := by
    rw [E4.weight_reindex]
    simp
  simpa only [hw, AperyMembership, E4.generated_reindex] using h

theorem canonical_box_mem_apery_one (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (haBound : ∀ i, a i < criticalExponent n i)
    (_hbBound : ∀ i, b i < criticalExponent n i) (u : Fin 4 → ℕ)
    (hu0 : u 0 < a 0) (hu1 : u 1 = 0)
    (hu2 : u 2 < criticalExponent n 2) (hu3 : u 3 < criticalExponent n 3) :
    AperyMembership n (n 1) (weight n u) := by
  exact canonical_box_mem_apery_reindexed n a b hc hn hminimal ha hb hsym
    splitRotation hrows.rotate haBound u hu1 hu2 hu3 hu0

theorem canonical_box_mem_apery_two (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (haBound : ∀ i, a i < criticalExponent n i)
    (_hbBound : ∀ i, b i < criticalExponent n i) (u : Fin 4 → ℕ)
    (hu0 : u 0 < criticalExponent n 0) (hu1 : u 1 < a 1)
    (hu2 : u 2 = 0) (hu3 : u 3 < criticalExponent n 3) :
    AperyMembership n (n 2) (weight n u) := by
  let e := splitRotation.trans splitRotation
  apply canonical_box_mem_apery_reindexed n a b hc hn hminimal ha hb hsym e
    (by simpa only [e, Equiv.trans_apply] using hrows.rotate.rotate) haBound u
    <;> simpa only [e, Equiv.trans_apply, splitRotation_zero, splitRotation_one,
      splitRotation_two, splitRotation_three]

theorem canonical_box_mem_apery_three (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (haBound : ∀ i, a i < criticalExponent n i)
    (_hbBound : ∀ i, b i < criticalExponent n i) (u : Fin 4 → ℕ)
    (hu0 : u 0 < criticalExponent n 0) (hu1 : u 1 < criticalExponent n 1)
    (hu2 : u 2 < a 2) (hu3 : u 3 = 0) :
    AperyMembership n (n 3) (weight n u) := by
  let e := (splitRotation.trans splitRotation).trans splitRotation
  apply canonical_box_mem_apery_reindexed n a b hc hn hminimal ha hb hsym e
    (by simpa only [e, Equiv.trans_apply] using hrows.rotate.rotate.rotate) haBound u
    <;> simpa only [e, Equiv.trans_apply, splitRotation_zero, splitRotation_one,
      splitRotation_two, splitRotation_three]

end E4.Classification
