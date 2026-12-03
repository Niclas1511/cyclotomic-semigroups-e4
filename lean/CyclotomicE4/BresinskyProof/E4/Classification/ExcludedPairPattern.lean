module

public import CyclotomicE4.BresinskyProof.E4.Classification.ExponentSplits

/-!
# Excluding the doubled-pair critical support pattern

Actual Apéry symmetry and intrinsic critical minimality exclude the pattern
in which the critical rows of X and Y both involve only Z and W, while
the critical rows of Z and W use X.  This is a numerical argument: no
presentation, Markov basis, or complete-intersection hypothesis occurs.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

/-- Any normalization to the intrinsic three-variable box gives a unique
normal top. If one coordinate only increases, that top dominates the
same coordinate in every actual Apéry factorization. -/
theorem apery_normalized_top_dominates (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc) (p i : Fin 4)
    (N : (Fin 4 → ℕ) → (Fin 4 → ℕ))
    (hN : ∀ d, AperyMembership n (n p) d → ∀ u, weight n u = d →
      N u p = 0 ∧ (∀ j, N u j < criticalExponent n j) ∧ weight n (N u) = d)
    (hinc : ∀ u, u i ≤ N u i)
    {v : Fin 4 → ℕ} (hv : weight n v = actualFrobenius n hc + n p)
    (hvp : v p = 0) (hvb : ∀ j, v j < criticalExponent n j)
    {d : ℕ} (hd : AperyMembership n (n p) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) : u i ≤ v i := by
  have hm : Generated n (n p) := by simpa using generated_mul_generator n p 1
  obtain ⟨w, hw⟩ := (standardSymmetric_implies_aperyComplements n hc hgap hsym
    (hn p) hm d hd).1
  have hbound := apery_le_actualFrobenius_add n hc hd
  have hsum : weight n (u + w) = actualFrobenius n hc + n p := by
    rw [weight_add, hu, hw]
    omega
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn p)
  obtain ⟨hzp, hzb, hzw⟩ := hN _ htop (u + w) hsum
  have heq := undercritical_box_weight_injective n hn p (N (u + w)) v
    hzp hvp hzb hvb (hzw.trans hv.symm)
  have hle := hinc (u + w)
  rw [heq] at hle
  change u i + w i ≤ v i at hle
  omega

/-- Subcritical pure Apéry powers force every increasing nonparameter
coordinate of a normal top to attain its intrinsic upper bound. -/
theorem apery_normalized_top_coordinate (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc) (p i : Fin 4)
    (hip : i ≠ p) (N : (Fin 4 → ℕ) → (Fin 4 → ℕ))
    (hN : ∀ d, AperyMembership n (n p) d → ∀ u, weight n u = d →
      N u p = 0 ∧ (∀ j, N u j < criticalExponent n j) ∧ weight n (N u) = d)
    (hinc : ∀ u, u i ≤ N u i)
    {v : Fin 4 → ℕ} (hv : weight n v = actualFrobenius n hc + n p)
    (hvp : v p = 0) (hvb : ∀ j, v j < criticalExponent n j) :
    v i = criticalExponent n i - 1 := by
  have hk : criticalExponent n i - 1 < criticalExponent n i :=
    Nat.sub_lt (criticalExponent_pos n hn i) (by omega)
  have hpure := subcritical_pure_mem_apery n hn p i hip _ hk
  have hdom := apery_normalized_top_dominates n hc hgap hn hsym p i N hN hinc
    hv hvp hvb hpure (weight_single n i (criticalExponent n i - 1))
  have hle : criticalExponent n i - 1 ≤ v i := by simpa using hdom
  have hi := hvb i
  omega

/-- Normalize only Y using a critical row Y^{c₁}=Z^{b₂}W^{b₃}.
Both active coordinates Z and W weakly increase. -/
noncomputable def pairNormalize (n b u : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![0, u 1 % criticalExponent n 1,
      u 2 + (u 1 / criticalExponent n 1) * b 2,
      u 3 + (u 1 / criticalExponent n 1) * b 3]

theorem pairNormalize_weight (n b u : Fin 4 → ℕ)
    (hrow : criticalExponent n 1 * n 1 = b 2 * n 2 + b 3 * n 3)
    (hu : u 0 = 0) : weight n (pairNormalize n b u) = weight n u := by
  have hdiv := Nat.mod_add_div' (u 1) (criticalExponent n 1)
  simp only [split_weight_four, pairNormalize, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [hu]
  nlinarith [congrArg (fun x => (u 1 / criticalExponent n 1) * x) hrow]

/-- The doubled-pair support normalizes every actual Apéry factorization
into the intrinsic box, despite the lack of a common-parameter cover. -/
theorem pairNormalize_undercritical (n b w₂ w₃ : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i)
    (hrow : criticalExponent n 1 * n 1 = b 2 * n 2 + b 3 * n 3)
    (hw₂ : weight n w₂ = criticalExponent n 2 * n 2) (hp₂ : 0 < w₂ 0)
    (hw₃ : weight n w₃ = criticalExponent n 3 * n 3) (hp₃ : 0 < w₃ 0)
    {d : ℕ} (hd : AperyMembership n (n 0) d) {u : Fin 4 → ℕ}
    (hu : weight n u = d) :
    pairNormalize n b u 0 = 0 ∧
      (∀ i, pairNormalize n b u i < criticalExponent n i) ∧
      weight n (pairNormalize n b u) = d := by
  have hup := apery_factorization_parameter_zero n hn 0 hd hu
  have hw := (pairNormalize_weight n b u hrow hup).trans hu
  have hb₂ := apery_coordinate_lt_of_critical_witness n hn 0 2 w₂ hw₂ hp₂ hd hw
  have hb₃ := apery_coordinate_lt_of_critical_witness n hn 0 3 w₃ hw₃ hp₃ hd hw
  refine ⟨by simp [pairNormalize], ?_, hw⟩
  intro i
  fin_cases i
  · simpa [pairNormalize] using criticalExponent_pos n hn 0
  · simpa [pairNormalize] using Nat.mod_lt (u 1) (criticalExponent_pos n hn 1)
  · exact hb₂
  · exact hb₃

/-- Intrinsic exclusion of the doubled-pair support pattern.
The X and Y rows involve only Z,W, with subcritical coefficients in the X
row. Critical witnesses for Z,W use X. Symmetry makes this impossible. -/
theorem doubled_pair_critical_pattern_impossible (n a b w₂ w₃ : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc)
    (hrow₀ : criticalExponent n 0 * n 0 = a 2 * n 2 + a 3 * n 3)
    (hrow₁ : criticalExponent n 1 * n 1 = b 2 * n 2 + b 3 * n 3)
    (ha₂ : a 2 < criticalExponent n 2) (ha₃ : a 3 < criticalExponent n 3)
    (hw₂ : weight n w₂ = criticalExponent n 2 * n 2) (hp₂ : 0 < w₂ 0)
    (hw₃ : weight n w₃ = criticalExponent n 3 * n 3) (hp₃ : 0 < w₃ 0) : False := by
  let N := pairNormalize n b
  have hN : ∀ d, AperyMembership n (n 0) d → ∀ u, weight n u = d →
      N u 0 = 0 ∧ (∀ j, N u j < criticalExponent n j) ∧ weight n (N u) = d := by
    intro d hd u hu
    exact pairNormalize_undercritical n b w₂ w₃ hn hrow₁ hw₂ hp₂ hw₃ hp₃ hd hu
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn 0)
  obtain ⟨u, hu⟩ := htop.1
  obtain ⟨hv0, hvb, hvw⟩ := hN _ htop u hu
  let v := N u
  have hv₂ : v 2 = criticalExponent n 2 - 1 :=
    apery_normalized_top_coordinate n hc hgap hn hsym 0 2 (by decide) N hN
      (fun u => by simp [N, pairNormalize]) hvw hv0 hvb
  have hv₃ : v 3 = criticalExponent n 3 - 1 :=
    apery_normalized_top_coordinate n hc hgap hn hsym 0 3 (by decide) N hN
      (fun u => by simp [N, pairNormalize]) hvw hv0 hvb
  let z : Fin 4 → ℕ := ![criticalExponent n 0, v 1, v 2 - a 2, v 3 - a 3]
  have h₂ : v 2 - a 2 + a 2 = v 2 := by omega
  have h₃ : v 3 - a 3 + a 3 = v 3 := by omega
  have hz : weight n z = actualFrobenius n hc + n 0 := by
    have hvw' : weight n v = actualFrobenius n hc + n 0 := hvw
    have hv0' : v 0 = 0 := hv0
    rw [split_weight_four] at hvw' ⊢
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hv0'] at hvw'
    nlinarith only [hrow₀, hvw', congrArg (fun x => x * n 2) h₂,
      congrArg (fun x => x * n 3) h₃]
  have hz0 := apery_factorization_parameter_zero n hn 0 htop hz
  have hpos : 0 < z 0 := by simpa [z] using criticalExponent_pos n hn 0
  omega

end E4.Classification
