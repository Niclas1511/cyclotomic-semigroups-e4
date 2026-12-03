module

public import CyclotomicE4.BresinskyProof.E4.Classification.BoundedFibers
public import CyclotomicE4.BresinskyProof.E4.Classification.Symmetry

/-!
# Intrinsic exponent splits in the nondegenerate four-cycle

This is the numerical Apéry argument in Bresinsky, Theorem 3, p. 213.
The four critical rows are assumed, but their critical exponents are the
intrinsic least exponents.  Neither a presentation ideal nor a Markov
basis is assumed.  Symmetry forces the exponent split identities.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

/-- The canonical four-cycle of actual critical numerical equalities.
The left exponents are intrinsic; split sums are not assumed. -/
def BresinskyCriticalRows (n a b : Fin 4 → ℕ) : Prop :=
  criticalExponent n 0 * n 0 = b 2 * n 2 + a 3 * n 3 ∧
  criticalExponent n 1 * n 1 = a 0 * n 0 + b 3 * n 3 ∧
  criticalExponent n 2 * n 2 = b 0 * n 0 + a 1 * n 1 ∧
  criticalExponent n 3 * n 3 = b 1 * n 1 + a 2 * n 2

/-- Four-coordinate weights expanded, with no proposed ideal involved. -/
theorem split_weight_four (n u : Fin 4 → ℕ) :
    weight n u = u 0 * n 0 + u 1 * n 1 + u 2 * n 2 + u 3 * n 3 := by
  exact Fin.sum_univ_four _

/-- A single parameter-using critical witness already bounds that one
coordinate in every actual Apéry factorization. -/
theorem apery_coordinate_lt_of_critical_witness (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (p i : Fin 4) (w : Fin 4 → ℕ)
    (hw : weight n w = criticalExponent n i * n i) (hwp : 0 < w p)
    {d : ℕ} (hd : AperyMembership n (n p) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) : u i < criticalExponent n i := by
  by_contra hnot
  have hci : criticalExponent n i ≤ u i := by omega
  let r := u - Pi.single i (criticalExponent n i)
  have heq := single_add_sub_eq u i (criticalExponent n i) hci
  have hweight := congrArg (weight n) heq
  rw [weight_add, weight_single, hu] at hweight
  change criticalExponent n i * n i + weight n r = d at hweight
  have hreplace : weight n (r + w) = d := by rw [weight_add, hw]; omega
  have hpzero := apery_factorization_parameter_zero n hn p hd hreplace
  have hpos : 0 < (r + w) p := by change 0 < r p + w p; omega
  omega

/-- For parameter X, the Y and Z critical relations use X. -/
theorem cycle_apery_active_bounds (n a b : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hrows : BresinskyCriticalRows n a b) {d : ℕ}
    (hd : AperyMembership n (n 0) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) :
    u 1 < criticalExponent n 1 ∧ u 2 < criticalExponent n 2 := by
  constructor
  · apply apery_coordinate_lt_of_critical_witness n hn 0 1 ![a 0, 0, 0, b 3]
      (by simpa [split_weight_four] using hrows.2.1.symm) (by simpa using ha 0) hd hu
  · apply apery_coordinate_lt_of_critical_witness n hn 0 2 ![b 0, a 1, 0, 0]
      (by simpa [split_weight_four] using hrows.2.2.1.symm) (by simpa using hb 0) hd hu

/-- Divide the W exponent by its intrinsic critical exponent and replace
W^{c₃} by Y^{b₁} Z^{a₂}. Y and Z can only increase. -/
noncomputable def cycleNormalize (n a b u : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![0, u 1 + (u 3 / criticalExponent n 3) * b 1,
      u 2 + (u 3 / criticalExponent n 3) * a 2,
      u 3 % criticalExponent n 3]

theorem cycleNormalize_weight (n a b u : Fin 4 → ℕ)
    (hrows : BresinskyCriticalRows n a b) (hu : u 0 = 0) :
    weight n (cycleNormalize n a b u) = weight n u := by
  have hdiv := Nat.mod_add_div' (u 3) (criticalExponent n 3)
  have hrow := hrows.2.2.2
  simp only [split_weight_four, cycleNormalize, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [hu]
  nlinarith [congrArg (fun x => (u 3 / criticalExponent n 3) * x) hrow]

theorem cycleNormalize_one_le (n a b u : Fin 4 → ℕ) :
    u 1 ≤ cycleNormalize n a b u 1 := by
  simp [cycleNormalize]

theorem cycleNormalize_two_le (n a b u : Fin 4 → ℕ) :
    u 2 ≤ cycleNormalize n a b u 2 := by
  simp [cycleNormalize]

/-- Every actual Apéry element has an undercritical normal vector. Only
the passive W coordinate is normalized; no confluence or ideal is assumed. -/
theorem cycleNormalize_undercritical (n a b : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hrows : BresinskyCriticalRows n a b) {d : ℕ}
    (hd : AperyMembership n (n 0) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) :
    (cycleNormalize n a b u) 0 = 0 ∧
      (∀ i, cycleNormalize n a b u i < criticalExponent n i) ∧
      weight n (cycleNormalize n a b u) = d := by
  have hup := apery_factorization_parameter_zero n hn 0 hd hu
  have hw := (cycleNormalize_weight n a b u hrows hup).trans hu
  have hactive := cycle_apery_active_bounds n a b hn ha hb hrows hd hw
  refine ⟨by simp [cycleNormalize], ?_, hw⟩
  intro i
  fin_cases i
  · simpa [cycleNormalize] using criticalExponent_pos n hn 0
  · exact hactive.1
  · exact hactive.2
  · simpa [cycleNormalize] using Nat.mod_lt (u 3) (criticalExponent_pos n hn 3)

/-- The normal vector of the top Apéry element dominates the Y and Z
coordinates of every actual factorization of every Apéry element. -/
theorem cycle_top_active_dominates (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    {v : Fin 4 → ℕ} (hv : weight n v = actualFrobenius n hc + n 0)
    (hv0 : v 0 = 0) (hvb : ∀ i, v i < criticalExponent n i)
    {d : ℕ} (hd : AperyMembership n (n 0) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) : u 1 ≤ v 1 ∧ u 2 ≤ v 2 := by
  have hm : Generated n (n 0) := by simpa using generated_mul_generator n 0 1
  obtain ⟨w, hw⟩ := (standardSymmetric_implies_aperyComplements n hc hgap hsym
    (hn 0) hm d hd).1
  have hbound := apery_le_actualFrobenius_add n hc hd
  have hsum : weight n (u + w) = actualFrobenius n hc + n 0 := by
    rw [weight_add, hu, hw]
    omega
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 0)
  obtain ⟨hz0, hzb, hzw⟩ := cycleNormalize_undercritical n a b hn ha hb hrows htop hsum
  have heq := undercritical_box_weight_injective n hn 0
    (cycleNormalize n a b (u + w)) v hz0 hv0 hzb hvb (hzw.trans hv.symm)
  have h1 := cycleNormalize_one_le n a b (u + w)
  have h2 := cycleNormalize_two_le n a b (u + w)
  rw [heq] at h1 h2
  change u 1 + w 1 ≤ v 1 at h1
  change u 2 + w 2 ≤ v 2 at h2
  omega

/-- The intrinsic normal top has maximal possible Y and Z exponents.
Its W exponent is deliberately not identified here. -/
theorem cycle_top_normal_exists (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b) :
    ∃ v : Fin 4 → ℕ, weight n v = actualFrobenius n hc + n 0 ∧ v 0 = 0 ∧
      (∀ i, v i < criticalExponent n i) ∧
      v 1 = criticalExponent n 1 - 1 ∧ v 2 = criticalExponent n 2 - 1 := by
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 0)
  obtain ⟨u, hu⟩ := htop.1
  obtain ⟨hv0, hvb, hvw⟩ := cycleNormalize_undercritical n a b hn ha hb hrows htop hu
  let v := cycleNormalize n a b u
  have h1 : criticalExponent n 1 - 1 < criticalExponent n 1 :=
    Nat.sub_lt (criticalExponent_pos n hn 1) (by omega)
  have h2 : criticalExponent n 2 - 1 < criticalExponent n 2 :=
    Nat.sub_lt (criticalExponent_pos n hn 2) (by omega)
  have hpure1 := subcritical_pure_mem_apery n hn 0 1 (by decide) _ h1
  have hpure2 := subcritical_pure_mem_apery n hn 0 2 (by decide) _ h2
  have hdom1 := cycle_top_active_dominates n a b hc hgap hn ha hb hsym hrows
    hvw hv0 hvb hpure1 (weight_single n 1 (criticalExponent n 1 - 1))
  have hdom2 := cycle_top_active_dominates n a b hc hgap hn ha hb hsym hrows
    hvw hv0 hvb hpure2 (weight_single n 2 (criticalExponent n 2 - 1))
  have hle1 : criticalExponent n 1 - 1 ≤ v 1 := by simpa [v] using hdom1.1
  have hle2 : criticalExponent n 2 - 1 ≤ v 2 := by simpa [v] using hdom2.2
  refine ⟨v, hvw, hv0, hvb, ?_, ?_⟩
  · have hbound : v 1 < criticalExponent n 1 := hvb 1
    omega
  · have hbound : v 2 < criticalExponent n 2 := hvb 2
    omega

/-- Bresinsky's p. 213 Apéry inequality for Z. A larger critical exponent
would turn the actual top Apéry element into a factorization using X. -/
theorem critical_split_inequality_two (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (hb1 : b 1 < criticalExponent n 1) (ha3 : a 3 < criticalExponent n 3) :
    criticalExponent n 2 ≤ a 2 + b 2 := by
  by_contra hnot
  have hc2 : a 2 + b 2 < criticalExponent n 2 := by omega
  obtain ⟨v, hvw, hv0, hvb, hv1, hv2⟩ :=
    cycle_top_normal_exists n a b hc hgap hn ha hb hsym hrows
  let z : Fin 4 → ℕ :=
    ![criticalExponent n 0, v 1 - b 1, v 2 - a 2 - b 2,
      v 3 + criticalExponent n 3 - a 3]
  have hy : v 1 - b 1 + b 1 = v 1 := by omega
  have hz : v 2 - a 2 - b 2 + a 2 + b 2 = v 2 := by omega
  have hw : v 3 + criticalExponent n 3 - a 3 + a 3 =
      v 3 + criticalExponent n 3 := by omega
  have hzweight : weight n z = actualFrobenius n hc + n 0 := by
    rw [split_weight_four] at hvw ⊢
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [hv0] at hvw
    have hr0 := hrows.1
    have hr3 := hrows.2.2.2
    nlinarith [congrArg (fun x => x * n 1) hy,
      congrArg (fun x => x * n 2) hz, congrArg (fun x => x * n 3) hw]
  have hzero := apery_factorization_parameter_zero n hn 0
    (actualFrobenius_add_mem_apery n hc hgap (hn 0)) hzweight
  have hpos : 0 < z 0 := by simpa [z] using criticalExponent_pos n hn 0
  omega

/-- Intrinsic criticality is unchanged by an actual generator permutation. -/
theorem criticalMultiple_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (i : Fin 4) (k : ℕ) :
    CriticalMultiple (fun j => n (e j)) i k ↔ CriticalMultiple n (e i) k := by
  constructor
  · rintro ⟨hk, u, hui, huw⟩
    exact ⟨hk, fun j => u (e.symm j), by simpa using hui,
      (E4.weight_reindex e n u).symm.trans huw⟩
  · rintro ⟨hk, u, hui, huw⟩
    refine ⟨hk, fun j => u (e j), hui, ?_⟩
    rw [E4.weight_reindex]
    simpa using huw

/-- The least genuine critical exponent, rather than a chosen row exponent,
transports under generator renaming. -/
theorem criticalExponent_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (i : Fin 4) :
    criticalExponent (fun j => n (e j)) i = criticalExponent n (e i) := by
  unfold criticalExponent
  congr 1
  ext k
  exact criticalMultiple_reindex e n i k

theorem actualFrobenius_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) :
    actualFrobenius (fun i => n (e i)) (E4.cofinite_reindex e n hc) =
      actualFrobenius n hc := by
  unfold actualFrobenius
  congr 1
  ext d
  simp only [mem_semigroupGaps, E4.generated_reindex]

theorem standardSymmetric_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hsym : StandardSymmetric n hc) :
    StandardSymmetric (fun i => n (e i)) (E4.cofinite_reindex e n hc) := by
  unfold StandardSymmetric at hsym ⊢
  rw [actualFrobenius_reindex]
  simpa only [E4.generated_reindex] using hsym

/-- The four-cycle rotation, explicitly realized as a genuine permutation. -/
noncomputable def splitRotation : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective ![1, 2, 3, 0] (by decide)

@[simp] theorem splitRotation_zero : splitRotation 0 = 1 := rfl
@[simp] theorem splitRotation_one : splitRotation 1 = 2 := rfl
@[simp] theorem splitRotation_two : splitRotation 2 = 3 := rfl
@[simp] theorem splitRotation_three : splitRotation 3 = 0 := rfl

theorem BresinskyCriticalRows.rotate {n a b : Fin 4 → ℕ}
    (hrows : BresinskyCriticalRows n a b) :
    BresinskyCriticalRows (fun i => n (splitRotation i))
      (fun i => a (splitRotation i)) (fun i => b (splitRotation i)) := by
  unfold BresinskyCriticalRows at hrows ⊢
  simp only [criticalExponent_reindex, splitRotation_zero, splitRotation_one,
    splitRotation_two, splitRotation_three]
  exact ⟨by omega, by omega, hrows.2.2.2, hrows.1⟩

/-- The Apéry inequality applied after any actual generator renaming for
which the canonical four critical rows hold. -/
theorem critical_split_inequality_reindexed (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (e : Fin 4 ≃ Fin 4)
    (hrows : BresinskyCriticalRows (fun i => n (e i))
      (fun i => a (e i)) (fun i => b (e i)))
    (hb1 : b (e 1) < criticalExponent n (e 1))
    (ha3 : a (e 3) < criticalExponent n (e 3)) :
    criticalExponent n (e 2) ≤ a (e 2) + b (e 2) := by
  have hgap' : ∃ g, ¬ Generated (fun i => n (e i)) g := by
    simpa only [E4.generated_reindex] using hgap
  have h := critical_split_inequality_two
    (fun i => n (e i)) (fun i => a (e i)) (fun i => b (e i))
    (E4.cofinite_reindex e n hc) hgap' (fun i => hn (e i))
    (fun i => ha (e i)) (fun i => hb (e i))
    (standardSymmetric_reindex e n hc hsym) hrows
    (by simpa only [criticalExponent_reindex] using hb1)
    (by simpa only [criticalExponent_reindex] using ha3)
  simpa only [criticalExponent_reindex] using h

/-- All four actual critical exponents satisfy the Apéry inequalities. -/
theorem critical_split_inequalities (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (haBound : ∀ i, a i < criticalExponent n i)
    (hbBound : ∀ i, b i < criticalExponent n i) :
    ∀ i, criticalExponent n i ≤ a i + b i := by
  let e₁ := splitRotation
  let e₂ := splitRotation.trans splitRotation
  let e₃ := e₂.trans splitRotation
  have hrows₁ := hrows.rotate
  have hrows₂ := hrows₁.rotate
  have hrows₃ := hrows₂.rotate
  have h2 := critical_split_inequality_two n a b hc hgap hn ha hb hsym hrows
    (hbBound 1) (haBound 3)
  have h3 := critical_split_inequality_reindexed n a b hc hgap hn ha hb hsym
    e₁ hrows₁ (hbBound _) (haBound _)
  have h0 := critical_split_inequality_reindexed n a b hc hgap hn ha hb hsym
    e₂ (by simpa only [e₂, Equiv.trans_apply] using hrows₂) (hbBound _) (haBound _)
  have h1 := critical_split_inequality_reindexed n a b hc hgap hn ha hb hsym
    e₃ (by simpa only [e₃, e₂, Equiv.trans_apply] using hrows₃) (hbBound _) (haBound _)
  simp only [e₁, e₂, e₃, Equiv.trans_apply, splitRotation_zero,
    splitRotation_two, splitRotation_three] at h3 h0 h1
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Positivity makes a weighted equality of componentwise inequalities
rigid. This elementary step is independent of semigroup theory. -/
theorem four_weighted_inequalities_are_equalities (n c s : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hle : ∀ i, c i ≤ s i)
    (hsum : c 0 * n 0 + c 1 * n 1 + c 2 * n 2 + c 3 * n 3 =
      s 0 * n 0 + s 1 * n 1 + s 2 * n 2 + s 3 * n 3) : c = s := by
  have h0 := Nat.mul_le_mul_right (n 0) (hle 0)
  have h1 := Nat.mul_le_mul_right (n 1) (hle 1)
  have h2 := Nat.mul_le_mul_right (n 2) (hle 2)
  have h3 := Nat.mul_le_mul_right (n 3) (hle 3)
  have he0 : c 0 * n 0 = s 0 * n 0 := by omega
  have he1 : c 1 * n 1 = s 1 * n 1 := by omega
  have he2 : c 2 * n 2 = s 2 * n 2 := by omega
  have he3 : c 3 * n 3 = s 3 * n 3 := by omega
  funext i
  fin_cases i
  · exact Nat.eq_of_mul_eq_mul_right (hn 0) he0
  · exact Nat.eq_of_mul_eq_mul_right (hn 1) he1
  · exact Nat.eq_of_mul_eq_mul_right (hn 2) he2
  · exact Nat.eq_of_mul_eq_mul_right (hn 3) he3

/-- Bresinsky's split-sum identities are derived from actual symmetry,
intrinsic critical minimality and the numerical four-cycle rows.
No fifth relation, presentation ideal, or Markov basis is assumed. -/
theorem intrinsic_bresinsky_exponent_splits (n a b : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hsym : StandardSymmetric n hc) (hrows : BresinskyCriticalRows n a b)
    (haBound : ∀ i, a i < criticalExponent n i)
    (hbBound : ∀ i, b i < criticalExponent n i) :
    ∀ i, criticalExponent n i = a i + b i := by
  have hgap : ∃ g, ¬ Generated n g := ⟨1, one_not_generated n hn hminimal⟩
  have hle := critical_split_inequalities n a b hc hgap hn ha hb hsym hrows
    haBound hbBound
  have hsum : criticalExponent n 0 * n 0 + criticalExponent n 1 * n 1 +
      criticalExponent n 2 * n 2 + criticalExponent n 3 * n 3 =
      (a 0 + b 0) * n 0 + (a 1 + b 1) * n 1 +
      (a 2 + b 2) * n 2 + (a 3 + b 3) * n 3 := by
    obtain ⟨h0, h1, h2, h3⟩ := hrows
    nlinarith
  have heq := four_weighted_inequalities_are_equalities n (criticalExponent n)
    (fun i => a i + b i) hn hle hsum
  exact fun i => congrFun heq i

end E4.Classification
