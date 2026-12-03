module

public import CyclotomicE4.BresinskyProof.E4.Classification.Symmetry
public import CyclotomicE4.BresinskyProof.E4.Classification.BoundedFibers

/-!
# The actual rectangular Apéry set in the common-parameter case

The box is not an input.  Intrinsic critical coefficients, actual symmetry,
and actual critical witnesses using one common parameter force the whole
Apéry set to be this box.  No Markov basis or CI conclusion is assumed.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

/-- The intrinsic undercritical box in the three nonparameter variables. -/
def RectangularBox (n : Fin 4 → ℕ) (p : Fin 4) (u : Fin 4 → ℕ) : Prop :=
  u p = 0 ∧ ∀ i, u i < criticalExponent n i

/-- Its coordinatewise upper corner. -/
noncomputable def rectangularTop (n : Fin 4 → ℕ) (p : Fin 4) : Fin 4 → ℕ :=
  fun i => if i = p then 0 else criticalExponent n i - 1

/-- Complementary actual Apéry factors add to the unique top factorization. -/
theorem apery_factorization_le_top (n : Fin 4 → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (p : Fin 4)
    (hcover : CriticalParameterCover n p) {d : ℕ}
    (hd : AperyMembership n (n p) d) {u v : Fin 4 → ℕ}
    (hu : weight n u = d)
    (hv : weight n v = actualFrobenius n hc + n p) : u ≤ v := by
  have hm : Generated n (n p) := by simpa using generated_mul_generator n p 1
  have hcomp := standardSymmetric_implies_aperyComplements n hc hgap hsym
    (hn p) hm d hd
  obtain ⟨w, hw⟩ := hcomp.1
  have hbound := apery_le_actualFrobenius_add n hc hd
  have hsum : weight n (u + w) = actualFrobenius n hc + n p := by
    rw [weight_add, hu, hw]
    omega
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn p)
  have heq := apery_factorization_unique n hn p hcover htop hsum hv
  intro i
  calc
    u i ≤ u i + w i := Nat.le_add_right _ _
    _ = v i := congrFun heq i

/-- Every coordinate of the actual top factorization is forced to be its
intrinsic critical bound minus one. -/
theorem apery_top_factorization_eq_rectangularTop (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc) (p : Fin 4)
    (hcover : CriticalParameterCover n p) {v : Fin 4 → ℕ}
    (hv : weight n v = actualFrobenius n hc + n p) :
    v = rectangularTop n p := by
  have htop := actualFrobenius_add_mem_apery n hc hgap (hn p)
  have hvp := apery_factorization_parameter_zero n hn p htop hv
  have hvbound := apery_factorization_undercritical n hn p hcover htop hv
  funext i
  by_cases hip : i = p
  · subst i
    simpa only [rectangularTop, ite_true] using hvp
  · have hci := criticalExponent_pos n hn i
    have hk : criticalExponent n i - 1 < criticalExponent n i := by omega
    have hpure := subcritical_pure_mem_apery n hn p i hip _ hk
    have hle := apery_factorization_le_top n hc hgap hn hsym p hcover hpure
      (weight_single n i (criticalExponent n i - 1)) hv
    have hcoord : criticalExponent n i - 1 ≤ v i := by simpa using hle i
    have hi := hvbound i
    simp only [rectangularTop, if_neg hip]
    omega

theorem rectangularTop_weight (n : Fin 4 → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (p : Fin 4)
    (hcover : CriticalParameterCover n p) :
    weight n (rectangularTop n p) = actualFrobenius n hc + n p := by
  obtain ⟨v, hv⟩ := (actualFrobenius_add_mem_apery n hc hgap (hn p)).1
  rw [← apery_top_factorization_eq_rectangularTop n hc hgap hn hsym p hcover hv]
  exact hv

/-- The whole actual Apéry set is exactly the intrinsic three-dimensional box. -/
theorem apery_iff_rectangularBox (n : Fin 4 → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) (hn : ∀ i, 0 < n i)
    (hsym : StandardSymmetric n hc) (p : Fin 4)
    (hcover : CriticalParameterCover n p) (d : ℕ) :
    AperyMembership n (n p) d ↔ ∃ u, RectangularBox n p u ∧ weight n u = d := by
  constructor
  · intro hd
    obtain ⟨u, hu⟩ := hd.1
    exact ⟨u, ⟨apery_factorization_parameter_zero n hn p hd hu,
      apery_factorization_undercritical n hn p hcover hd hu⟩, hu⟩
  · rintro ⟨u, hu, hud⟩
    have htop := actualFrobenius_add_mem_apery n hc hgap (hn p)
    have hv := rectangularTop_weight n hc hgap hn hsym p hcover
    have huv : u ≤ rectangularTop n p := by
      intro i
      by_cases hip : i = p
      · subst i
        simp [rectangularTop, hu.1]
      · have hi := hu.2 i
        simp only [rectangularTop, if_neg hip]
        omega
    let w := rectangularTop n p - u
    have hdecomp : u + w = rectangularTop n p := by
      funext i
      exact Nat.add_sub_of_le (huv i)
    have hweight := congrArg (weight n) hdecomp
    rw [weight_add, hud, hv] at hweight
    apply apery_of_generated_semigroupLe n htop ⟨u, hud⟩
    exact ⟨weight n w, ⟨w, rfl⟩, hweight.symm⟩

theorem rectangularBox_weight_mem_apery (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc) (p : Fin 4)
    (hcover : CriticalParameterCover n p) {u : Fin 4 → ℕ}
    (hu : RectangularBox n p u) : AperyMembership n (n p) (weight n u) :=
  (apery_iff_rectangularBox n hc hgap hn hsym p hcover _).mpr ⟨u, hu, rfl⟩

theorem rectangularBox_factorizations_eq_singleton (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc) (p : Fin 4)
    (hcover : CriticalParameterCover n p) {u : Fin 4 → ℕ}
    (hu : RectangularBox n p u) : factorizations n (weight n u) = {u} := by
  exact apery_factorizations_eq_singleton n hn p hcover
    (rectangularBox_weight_mem_apery n hc hgap hn hsym p hcover hu) rfl

theorem rectangular_weight_finset_sum (n : Fin 4 → ℕ) (A : Finset (Fin 4))
    (w : Fin 4 → Fin 4 → ℕ) :
    weight n (∑ i ∈ A, w i) = ∑ i ∈ A, weight n (w i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih => simp [hi, weight_add, ih]

/-- A closed incoming critical-dependency subset would force a factorization
of an actual box element to use the forbidden common parameter. -/
theorem no_closed_incoming_critical_subset (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc) (p : Fin 4)
    (hcover : CriticalParameterCover n p) (A : Finset (Fin 4))
    (hA : A.Nonempty) (hpA : p ∉ A) (w : Fin 4 → Fin 4 → ℕ)
    (hw : ∀ i ∈ A, weight n (w i) = criticalExponent n i * n i)
    (hwp : ∀ i ∈ A, 0 < w i p)
    (hincoming : ∀ j ∈ A, ∃ i ∈ A, 0 < w i j) : False := by
  classical
  let b : Fin 4 → ℕ := fun i => if i ∈ A then criticalExponent n i - 1 else 0
  let v : Fin 4 → ℕ := fun i => if i ∈ A then 1 else 0
  let c : Fin 4 → ℕ := fun i => if i ∈ A then criticalExponent n i else 0
  let z : Fin 4 → ℕ := ∑ i ∈ A, w i
  have hb : RectangularBox n p b := by
    refine ⟨by simp [b, hpA], ?_⟩
    intro i
    have hci := criticalExponent_pos n hn i
    by_cases hi : i ∈ A
    · simp only [b, hi, ite_true]
      omega
    · simp only [b, hi, ite_false]
      exact hci
  have hvz : v ≤ z := by
    intro j
    by_cases hj : j ∈ A
    · obtain ⟨i, hi, hij⟩ := hincoming j hj
      have hle : w i j ≤ z j := by
        simp only [z, Finset.sum_apply]
        exact Finset.single_le_sum (f := fun i => w i j) (fun _ _ => Nat.zero_le _) hi
      simp only [v, hj, ite_true]
      omega
    · simp [v, hj]
  have hbc : b + v = c := by
    funext i
    have hci := criticalExponent_pos n hn i
    by_cases hi : i ∈ A
    · simp only [Pi.add_apply, b, v, c, hi, ite_true]
      omega
    · simp [b, v, c, hi]
  have hcw : weight n c = ∑ i ∈ A, criticalExponent n i * n i := by
    simp [weight, c, ite_mul]
  have hzw : weight n z = ∑ i ∈ A, criticalExponent n i * n i := by
    rw [rectangular_weight_finset_sum]
    exact Finset.sum_congr rfl hw
  let r := z - v
  have hvr : v + r = z := by
    funext i
    exact Nat.add_sub_of_le (hvz i)
  have hweight : weight n r = weight n b := by
    have h1 := congrArg (weight n) hbc
    have h2 := congrArg (weight n) hvr
    rw [weight_add, hcw] at h1
    rw [weight_add, hzw] at h2
    omega
  obtain ⟨i, hi⟩ := hA
  have hpos : 0 < z p := by
    have hle : w i p ≤ z p := by
      simp only [z, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => w i p) (fun _ _ => Nat.zero_le _) hi
    have hwip := hwp i hi
    omega
  have hrp : 0 < r p := by simp [r, v, hpA]; exact hpos
  have hapery := rectangularBox_weight_mem_apery n hc hgap hn hsym p hcover hb
  have hzero := apery_factorization_parameter_zero n hn p hapery hweight
  omega

end E4.Classification
