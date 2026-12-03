module

public import CyclotomicE4.BresinskyProof.E4.Classification.AnyParameterCI
public import CyclotomicE4.BresinskyProof.E4.Classification.SupportPattern
public import CyclotomicE4.BresinskyProof.E4.Classification.ExcludedPairPattern

/-!
# Actual critical support reduction in the non-CI case

Under the explicitly stated absence of pure critical witnesses and with
subcritical right-hand exponents, actual symmetry and non-CI force the
Bresinsky four-cycle. All changes of generators are genuine permutations;
the displayed positive coefficients are the selected witness coefficients.
-/

@[expose] public section
namespace E4.Classification.SupportReduction

open Cyclotomic Cyclotomic.Stretched

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048

/-- A row omitting its own coordinate and containing two positive entries
has at most one additional missing coordinate. A finite Boolean row check. -/
theorem two_positive_omissions_unique :
    ∀ (i : Fin 4) (mask : Fin 4 → Bool),
      mask i = false → 2 ≤ (Finset.univ.filter (fun j => mask j = true)).card →
      ∀ p q, p ≠ i → q ≠ i → mask p = false → mask q = false → p = q := by
  decide

theorem two_positive_with_omission_card :
    ∀ (i p : Fin 4) (mask : Fin 4 → Bool), i ≠ p →
      mask i = false → mask p = false →
      2 ≤ (Finset.univ.filter (fun j => mask j = true)).card →
      (Finset.univ.filter (fun j => mask j = true)).card = 2 := by
  decide

/-- Four missing-coordinate choices give an injection on four elements,
hence every row has a genuine extra omission and exactly two right variables. -/
theorem right_support_card_two (w : Fin 4 → Fin 4 → ℕ)
    (hself : ∀ i, w i i = 0)
    (htwo : ∀ i, 2 ≤ (Finset.univ.filter (fun j => 0 < w i j)).card)
    (hcommon : ∀ p, ∃ i, i ≠ p ∧ w i p = 0) :
    ∀ i, (Finset.univ.filter (fun j => 0 < w i j)).card = 2 := by
  choose miss hmiss hzero using hcommon
  have hinj : Function.Injective miss := by
    intro p q hpq
    apply two_positive_omissions_unique (miss p) (fun j => decide (0 < w (miss p) j))
      (by simp [hself]) (by simpa using htwo (miss p)) p q
    · exact (hmiss p).symm
    · rw [hpq]
      exact (hmiss q).symm
    · simp [hzero p]
    · rw [hpq]
      simp [hzero q]
  have hsurj : Function.Surjective miss :=
    (Finite.injective_iff_surjective).mp hinj
  intro i
  obtain ⟨p, hp⟩ := hsurj i
  have hpi : i ≠ p := hp ▸ hmiss p
  have hzip : w i p = 0 := hp ▸ hzero p
  simpa only [decide_eq_true_eq] using
    two_positive_with_omission_card i p (fun j => decide (0 < w i j)) hpi
      (by simp [hself]) (by simp [hzip]) (by simpa using htwo i)

/-- A derangement containing a two-cycle is conjugate to the two-pair pattern. -/
theorem pair_derangement_conjugacy :
    ∀ missing : Fin 4 → Fin 4, Function.Bijective missing →
      (∀ i, missing i ≠ i) → (∃ i, missing (missing i) = i) →
      ∃ e : Equiv.Perm (Fin 4),
        missing (e 0) = e 1 ∧ missing (e 1) = e 0 ∧
        missing (e 2) = e 3 ∧ missing (e 3) = e 2 := by
  decide

/-- The doubled-pair support exclusion applies after any actual generator
permutation; only the stated intrinsic subcritical coefficients are used. -/
theorem omission_no_two_cycle (n : Fin 4 → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (w : Fin 4 → Fin 4 → ℕ)
    (hw : ∀ i, weight n (w i) = criticalExponent n i * n i)
    (hbound : ∀ i j, w i j < criticalExponent n j)
    (missing : Fin 4 → Fin 4) (hbij : Function.Bijective missing)
    (hne : ∀ i, missing i ≠ i)
    (hsupport : ∀ i j, 0 < w i j ↔ j ≠ i ∧ j ≠ missing i) :
    ∀ i, missing (missing i) ≠ i := by
  intro i hi
  obtain ⟨e, h01, h10, h23, h32⟩ :=
    pair_derangement_conjugacy missing hbij hne ⟨i, hi⟩
  let m := fun j => n (e j)
  let v := fun i j => w (e i) (e j)
  have hc' : CofiniteGenerated m := E4.cofinite_reindex e n hc
  have hn' : ∀ j, 0 < m j := fun j => hn (e j)
  have hgap' : ∃ g, ¬ Generated m g := by
    obtain ⟨g, hg⟩ := hgap
    exact ⟨g, fun h => hg ((E4.generated_reindex e n g).mp h)⟩
  have hsym' : StandardSymmetric m hc' := standardSymmetric_reindex e n hc hsym
  have hvw : ∀ j, weight m (v j) = criticalExponent m j * m j := by
    intro j
    rw [E4.weight_reindex, criticalExponent_reindex]
    simpa [v] using hw (e j)
  have hvb : ∀ j k, v j k < criticalExponent m k := by
    intro j k
    rw [criticalExponent_reindex]
    exact hbound (e j) (e k)
  have hv00 : v 0 0 = 0 := by
    have h : ¬ 0 < v 0 0 := by simp [v, hsupport]
    omega
  have hv01 : v 0 1 = 0 := by
    have h : ¬ 0 < v 0 1 := by simp [v, hsupport, h01]
    omega
  have hv10 : v 1 0 = 0 := by
    have h : ¬ 0 < v 1 0 := by simp [v, hsupport, h10]
    omega
  have hv11 : v 1 1 = 0 := by
    have h : ¬ 0 < v 1 1 := by simp [v, hsupport]
    omega
  have hv20 : 0 < v 2 0 := by
    apply (hsupport (e 2) (e 0)).mpr
    rw [h23]
    exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
  have hv30 : 0 < v 3 0 := by
    apply (hsupport (e 3) (e 0)).mpr
    rw [h32]
    exact ⟨e.injective.ne (by decide), e.injective.ne (by decide)⟩
  have hr0 : criticalExponent m 0 * m 0 = v 0 2 * m 2 + v 0 3 * m 3 := by
    have h := hvw 0
    rw [split_weight_four, hv00, hv01] at h
    simpa using h.symm
  have hr1 : criticalExponent m 1 * m 1 = v 1 2 * m 2 + v 1 3 * m 3 := by
    have h := hvw 1
    rw [split_weight_four, hv10, hv11] at h
    simpa using h.symm
  exact doubled_pair_critical_pattern_impossible m (v 0) (v 1) (v 2) (v 3)
    hc' hgap' hn' hsym' hr0 hr1 (hvb 0 2) (hvb 0 3)
    (hvw 2) hv20 (hvw 3) hv30

/-- Extract the canonical positive coefficient rows from an actual
four-cycle support, retaining all intrinsic subcritical bounds. -/
theorem coefficient_rows_of_cycle (n : Fin 4 → ℕ) (w : Fin 4 → Fin 4 → ℕ)
    (hw : ∀ i, weight n (w i) = criticalExponent n i * n i)
    (hbound : ∀ i j, w i j < criticalExponent n j)
    (missing : Fin 4 → Fin 4)
    (hsupport : ∀ i j, 0 < w i j ↔ j ≠ i ∧ j ≠ missing i)
    (e : Equiv.Perm (Fin 4)) (he : ∀ i, missing (e i) = e (canonicalOmission i)) :
    ∃ a b : Fin 4 → ℕ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      BresinskyCriticalRows (fun i => n (e i)) a b ∧
      (∀ i, a i < criticalExponent (fun j => n (e j)) i) ∧
      (∀ i, b i < criticalExponent (fun j => n (e j)) i) := by
  let m := fun j => n (e j)
  let v := fun i j => w (e i) (e j)
  have hvw : ∀ j, weight m (v j) = criticalExponent m j * m j := by
    intro j
    rw [E4.weight_reindex, criticalExponent_reindex]
    simpa [v] using hw (e j)
  have hvb : ∀ j k, v j k < criticalExponent m k := by
    intro j k
    rw [criticalExponent_reindex]
    exact hbound (e j) (e k)
  have hpos : ∀ i j, 0 < v i j ↔ j ≠ i ∧ j ≠ canonicalOmission i := by
    intro i j
    change 0 < w (e i) (e j) ↔ _
    rw [hsupport, he]
    exact and_congr e.injective.ne_iff e.injective.ne_iff
  have hz : ∀ i j, j = i ∨ j = canonicalOmission i → v i j = 0 := by
    intro i j hij
    have h : ¬ 0 < v i j := by rw [hpos]; tauto
    omega
  let a : Fin 4 → ℕ := ![v 1 0, v 2 1, v 3 2, v 0 3]
  let b : Fin 4 → ℕ := ![v 2 0, v 3 1, v 0 2, v 1 3]
  have ha : ∀ i, 0 < a i := by
    intro i
    fin_cases i <;> apply (hpos _ _).mpr <;> decide
  have hb : ∀ i, 0 < b i := by
    intro i
    fin_cases i <;> apply (hpos _ _).mpr <;> decide
  refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
  · unfold BresinskyCriticalRows
    have h0 := hvw 0
    have h1 := hvw 1
    have h2 := hvw 2
    have h3 := hvw 3
    rw [split_weight_four, hz 0 0 (by decide), hz 0 1 (by decide)] at h0
    rw [split_weight_four, hz 1 1 (by decide), hz 1 2 (by decide)] at h1
    rw [split_weight_four, hz 2 2 (by decide), hz 2 3 (by decide)] at h2
    rw [split_weight_four, hz 3 3 (by decide), hz 3 0 (by decide)] at h3
    simpa [a, b] using And.intro h0.symm
      (And.intro h1.symm (And.intro h2.symm h3.symm))
  · intro i
    fin_cases i
    · exact hvb 1 0
    · exact hvb 2 1
    · exact hvb 3 2
    · exact hvb 0 3
  · intro i
    fin_cases i
    · exact hvb 2 0
    · exact hvb 3 1
    · exact hvb 0 2
    · exact hvb 1 3

/-- The semigroup-specific classification reduction under the explicit
non-pure, subcritical witness hypotheses. Neither support pattern nor
permutation, positive coefficients, or critical row identity is assumed. -/
theorem support_reduction_bresinsky (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hnotCI : ¬ HasCompleteIntersectionPresentation (K := K) n)
    (w : Fin 4 → Fin 4 → ℕ) (hself : ∀ i, w i i = 0)
    (hw : ∀ i, weight n (w i) = criticalExponent n i * n i)
    (htwo : ∀ i, 2 ≤ (Finset.univ.filter (fun j => 0 < w i j)).card)
    (hbound : ∀ i j, w i j < criticalExponent n j) :
    ∃ (e : Equiv.Perm (Fin 4)) (a b : Fin 4 → ℕ),
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      BresinskyCriticalRows (fun i => n (e i)) a b ∧
      (∀ i, a i < criticalExponent (fun j => n (e j)) i) ∧
      (∀ i, b i < criticalExponent (fun j => n (e j)) i) := by
  have hcommon := noCommonVariable_of_nonCI K n hc hn hminimal hsym hnotCI w hself hw
  have hcard := right_support_card_two w hself htwo hcommon
  obtain ⟨missing, hne, hsupport⟩ := omission_map_of_two_right_variables w hself hcard
  have hsurj : Function.Surjective missing :=
    omission_surjective_of_no_common_variable w missing hsupport
      (fun j => by
        obtain ⟨i, hij, hz⟩ := hcommon j
        exact ⟨i, hij.symm, hz⟩)
  have hbij : Function.Bijective missing :=
    ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
  have hgap : ∃ g, ¬ Generated n g := ⟨1, one_not_generated_of_minimal n hn hminimal⟩
  have hno2 := omission_no_two_cycle n hc hgap hn hsym w hw hbound missing hbij hne hsupport
  obtain ⟨e, he⟩ := support_pattern_is_bresinsky missing hbij hne hno2
  obtain ⟨a, b, ha, hb, hrows, hab, hbb⟩ :=
    coefficient_rows_of_cycle n w hw hbound missing hsupport e he
  exact ⟨e, a, b, ha, hb, hrows, hab, hbb⟩

end E4.Classification.SupportReduction
