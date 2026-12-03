module

public import CyclotomicE4.BresinskyProof.E4.Classification.SupportReduction
public import CyclotomicE4.BresinskyProof.E4.Classification.CriticalKernel

/-!
# Intrinsic subcriticality of every nonpure critical witness

The hypotheses refer to actual critical exponents and actual symmetry.
The final result does not assume a bound or a presentation/Markov basis.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048

/-- No intrinsic critical degree has a factorization as a power of one
other minimal generator. -/
def NoPureCriticalPair (n : Fin 4 → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ k, criticalExponent n i * n i ≠ k * n j

/-- Every selected family of actual critical witnesses lacks a common
variable in its four full critical binomials. -/
def AllCriticalFamiliesNoCommon (n : Fin 4 → ℕ) : Prop :=
  ∀ w : Fin 4 → Fin 4 → ℕ,
    (∀ i, w i i = 0) →
    (∀ i, weight n (w i) = criticalExponent n i * n i) →
    ∀ p, ∃ i, i ≠ p ∧ w i p = 0

theorem critical_witness_two_positive_of_noPure (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hno : NoPureCriticalPair n)
    (i : Fin 4) (u : Fin 4 → ℕ) (hui : u i = 0)
    (huw : weight n u = criticalExponent n i * n i) :
    2 ≤ (Finset.univ.filter (fun j => 0 < u j)).card := by
  have hune : u ≠ 0 := by
    intro heq
    have hp := Nat.mul_pos (criticalExponent_pos n hn i) (hn i)
    rw [heq, weight_zero] at huw
    omega
  rcases CriticalKernel.pure_or_twoPositive u hune with ⟨j, hj, hpure⟩ | ht
  · have hij : i ≠ j := by
      intro heq
      subst j
      omega
    have hpw := congrArg (weight n) hpure
    rw [weight_single] at hpw
    exact (hno i j hij (u j) (huw.symm.trans hpw)).elim
  · exact ht

/-- The cardinality-two conclusion is independent of subcritical bounds:
NoPure and no common variable for every chosen actual family suffice. -/
theorem critical_witness_support_card_two (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hno : NoPureCriticalPair n)
    (hfamilies : AllCriticalFamiliesNoCommon n)
    (i : Fin 4) (u : Fin 4 → ℕ) (hui : u i = 0)
    (huw : weight n u = criticalExponent n i * n i) :
    (Finset.univ.filter (fun j => 0 < u j)).card = 2 := by
  let w := Function.update (criticalWitness n hn) i u
  have hself : ∀ j, w j j = 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [w] using hui
    · simp [w, hji]
  have hw : ∀ j, weight n (w j) = criticalExponent n j * n j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [w] using huw
    · simpa [w, hji] using criticalWitness_weight n hn j
  have htwo : ∀ j, 2 ≤ (Finset.univ.filter (fun k => 0 < w j k)).card :=
    fun j => critical_witness_two_positive_of_noPure n hn hno j (w j) (hself j) (hw j)
  have hc := SupportReduction.right_support_card_two w hself htwo (hfamilies w hself hw) i
  simpa [w] using hc

theorem noPureCriticalPair_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (hno : NoPureCriticalPair n) : NoPureCriticalPair (fun i => n (e i)) := by
  intro i j hij k
  rw [criticalExponent_reindex]
  exact hno (e i) (e j) (e.injective.ne hij) k

theorem allCriticalFamiliesNoCommon_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (hfamilies : AllCriticalFamiliesNoCommon n) :
    AllCriticalFamiliesNoCommon (fun i => n (e i)) := by
  intro w hself hw p
  let v := fun i j => w (e.symm i) (e.symm j)
  have hvself : ∀ i, v i i = 0 := fun i => hself (e.symm i)
  have hvw : ∀ i, weight n (v i) = criticalExponent n i * n i := by
    intro i
    have h := hw (e.symm i)
    rw [E4.weight_reindex, criticalExponent_reindex] at h
    simpa [v] using h
  obtain ⟨i, hip, hiz⟩ := hfamilies v hvself hvw (e p)
  refine ⟨e.symm i, ?_, ?_⟩
  · intro heq
    apply hip
    exact (e.apply_symm_apply i).symm.trans (congrArg e heq)
  · simpa [v] using hiz

/-- Two bijections agreeing outside one point agree at that point too. -/
theorem bijections_agree_at_last {α : Type*} {f g : α → α}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (i : α)
    (hoff : ∀ j, j ≠ i → f j = g j) : f i = g i := by
  obtain ⟨j, hj⟩ := hg.2 (f i)
  by_cases hji : j = i
  · simpa only [hji] using hj.symm
  · exact (hji (hf.1 ((hoff j hji).trans hj))).elim

/-- Every selected critical family has a genuine bijective omission map.
No bound on any numerical exponent is used here. -/
theorem critical_family_omission_bijective (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hno : NoPureCriticalPair n)
    (hfamilies : AllCriticalFamiliesNoCommon n)
    (w : Fin 4 → Fin 4 → ℕ) (hself : ∀ i, w i i = 0)
    (hw : ∀ i, weight n (w i) = criticalExponent n i * n i) :
    ∃ missing : Fin 4 → Fin 4, Function.Bijective missing ∧
      (∀ i, missing i ≠ i) ∧
      (∀ i j, 0 < w i j ↔ j ≠ i ∧ j ≠ missing i) := by
  have hcard : ∀ i, (Finset.univ.filter (fun j => 0 < w i j)).card = 2 :=
    fun i => critical_witness_support_card_two n hn hno hfamilies i (w i) (hself i) (hw i)
  obtain ⟨missing, hne, hsupport⟩ := omission_map_of_two_right_variables w hself hcard
  have hcommon := hfamilies w hself hw
  have hsurj : Function.Surjective missing :=
    omission_surjective_of_no_common_variable w missing hsupport
      (fun p => by
        obtain ⟨i, hip, hz⟩ := hcommon p
        exact ⟨i, hip.symm, hz⟩)
  exact ⟨missing, ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩, hne, hsupport⟩

/-- The support of an actual critical witness cannot depend on the chosen
factorization. Replacing just one row preserves the other three omissions,
so bijectivity preserves its own omission as well. -/
theorem critical_witness_support_invariant (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hno : NoPureCriticalPair n)
    (hfamilies : AllCriticalFamiliesNoCommon n)
    (i : Fin 4) (u v : Fin 4 → ℕ) (hui : u i = 0) (hvi : v i = 0)
    (huw : weight n u = criticalExponent n i * n i)
    (hvw : weight n v = criticalExponent n i * n i) :
    ∀ j, 0 < u j ↔ 0 < v j := by
  let w := Function.update (criticalWitness n hn) i u
  let z := Function.update (criticalWitness n hn) i v
  have hwself : ∀ j, w j j = 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [w] using hui
    · simp [w, hji]
  have hzself : ∀ j, z j j = 0 := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [z] using hvi
    · simp [z, hji]
  have hww : ∀ j, weight n (w j) = criticalExponent n j * n j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [w] using huw
    · simpa [w, hji] using criticalWitness_weight n hn j
  have hzw : ∀ j, weight n (z j) = criticalExponent n j * n j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa [z] using hvw
    · simpa [z, hji] using criticalWitness_weight n hn j
  obtain ⟨f, hf, hfself, hfs⟩ := critical_family_omission_bijective n hn hno hfamilies w hwself hww
  obtain ⟨g, hg, _hgself, hgs⟩ := critical_family_omission_bijective n hn hno hfamilies z hzself hzw
  have hoff : ∀ k, k ≠ i → f k = g k := by
    intro k hki
    by_contra hneq
    have hpositive : 0 < z k (f k) := (hgs k (f k)).mpr ⟨hfself k, hneq⟩
    have hzero : w k (f k) = 0 := by
      by_contra hnot
      have hh := (hfs k (f k)).mp (show 0 < w k (f k) by omega)
      exact hh.2 rfl
    have hsame : z k = w k := by simp [w, z, hki]
    rw [hsame, hzero] at hpositive
    omega
  have hfg := bijections_agree_at_last hf hg i hoff
  intro j
  have hu := hfs i j
  have hv := hgs i j
  rw [hfg] at hu
  simpa [w, z] using hu.trans hv.symm

/-- Every actual critical witness is intrinsically subcritical in all
coordinates. The proof uses support rigidity and one critical replacement;
no induction hypothesis, kernel statement, or Markov basis is assumed. -/
theorem critical_witness_subcritical_of_noPure_noCommon (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hno : NoPureCriticalPair n)
    (hfamilies : AllCriticalFamiliesNoCommon n)
    (i : Fin 4) (u : Fin 4 → ℕ) (hui : u i = 0)
    (huw : weight n u = criticalExponent n i * n i) :
    ∀ j, u j < criticalExponent n j := by
  intro j
  by_cases hij : i = j
  · subst j
    rw [hui]
    exact criticalExponent_pos n hn i
  by_contra hnot
  have huj : criticalExponent n j ≤ u j := by omega
  let v := criticalWitness n hn j
  have hvj : v j = 0 := criticalWitness_self n hn j
  have hvw : weight n v = criticalExponent n j * n j := criticalWitness_weight n hn j
  have hvi : v i = 0 := by
    by_contra hpos
    have hp := reciprocal_critical_witnesses_force_pure_pair n hn hij u v hui huw hvw huj (by omega)
    apply hno i j hij (criticalExponent n j)
    calc
      criticalExponent n i * n i = weight n u := huw.symm
      _ = criticalExponent n j * n j := by rw [hp.1, weight_single]
  let r := u - Pi.single j (criticalExponent n j)
  let u' := r + v
  have hdecomp : Pi.single j (criticalExponent n j) + r = u := single_add_sub_eq u j _ huj
  have hwr := congrArg (weight n) hdecomp
  rw [weight_add, weight_single, huw] at hwr
  have hu'w : weight n u' = criticalExponent n i * n i := by
    change criticalExponent n j * n j + weight n r = criticalExponent n i * n i at hwr
    rw [weight_add, hvw]
    omega
  have hu'i : u' i = 0 := by simp [u', r, hui, hvi, Pi.single_eq_of_ne hij]
  have hvc := critical_witness_support_card_two n hn hno hfamilies j v hvj hvw
  have hu'c := critical_witness_support_card_two n hn hno hfamilies i u' hu'i hu'w
  let A := Finset.univ.filter (fun k => 0 < v k)
  let B := Finset.univ.filter (fun k => 0 < u' k)
  have hAB : A ⊆ B := by
    intro k hk
    have hp : 0 < v k := (Finset.mem_filter.mp hk).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change 0 < r k + v k
    omega
  have hEq : A = B := Finset.eq_of_subset_of_card_le hAB (by
    change (Finset.univ.filter (fun k => 0 < u' k)).card ≤
      (Finset.univ.filter (fun k => 0 < v k)).card
    rw [hu'c, hvc])
  have hu'j : u' j = 0 := by
    by_contra hpos
    have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hjA : j ∈ A := hEq ▸ hjB
    have hp := (Finset.mem_filter.mp hjA).2
    omega
  have hinv := critical_witness_support_invariant n hn hno hfamilies i u u' hui hu'i huw hu'w j
  have hup : 0 < u j := (criticalExponent_pos n hn j).trans_le huj
  have hup' := hinv.mp hup
  omega

/-- The final intrinsic statement: symmetry and non-CI, together with the
absence of pure critical pairs, force every coordinate of every actual
critical witness below its own intrinsic critical coefficient. -/
theorem critical_witness_subcritical_of_symmetric_nonCI (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hnotCI : ¬ HasCompleteIntersectionPresentation (K := K) n)
    (hno : NoPureCriticalPair n) (i : Fin 4) (u : Fin 4 → ℕ)
    (hui : u i = 0) (huw : weight n u = criticalExponent n i * n i) :
    ∀ j, u j < criticalExponent n j := by
  exact critical_witness_subcritical_of_noPure_noCommon n hn hno
    (noCommonVariable_of_nonCI K n hc hn hminimal hsym hnotCI) i u hui huw

/-- In particular the actual self-free critical factorization is unique.
This is uniqueness in the complete numerical fiber, not in a move graph. -/
theorem critical_witness_unique_of_symmetric_nonCI (K : Type*) [Field K]
    (n : Fin 4 → ℕ) (hc : CofiniteGenerated n) (hn : ∀ i, 0 < n i)
    (hminimal : MinimalGenerators n) (hsym : StandardSymmetric n hc)
    (hnotCI : ¬ HasCompleteIntersectionPresentation (K := K) n)
    (hno : NoPureCriticalPair n) (i : Fin 4) (u v : Fin 4 → ℕ)
    (hui : u i = 0) (hvi : v i = 0)
    (huw : weight n u = criticalExponent n i * n i)
    (hvw : weight n v = criticalExponent n i * n i) : u = v := by
  have hu := critical_witness_subcritical_of_symmetric_nonCI K n hc hn hminimal hsym
    hnotCI hno i u hui huw
  have hv := critical_witness_subcritical_of_symmetric_nonCI K n hc hn hminimal hsym
    hnotCI hno i v hvi hvw
  exact undercritical_box_weight_injective n hn i u v hui hvi hu hv (huw.trans hvw.symm)

end E4.Classification
