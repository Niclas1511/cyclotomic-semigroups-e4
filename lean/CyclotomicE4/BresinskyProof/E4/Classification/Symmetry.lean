module

public import CyclotomicE4.BresinskyProof.E4.Reindex
public import CyclotomicE4.BresinskyProof.Cyclotomic.Stretched.Apery

/-!
# Actual Frobenius numbers and intrinsic Apéry symmetry

The finite gaps and Apéry sets are those of the genuinely generated
submonoid of `ℕ`.  No polynomial shape or proposed finite mask is an input.
The supremum convention assigns zero to an empty gap set; all statements
that use a Frobenius gap explicitly assume that a gap exists.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

variable {ι : Type*} [Fintype ι]

/-- The maximum of the actual finite gap set (zero for the empty set). -/
noncomputable def actualFrobenius (n : ι → ℕ) (hc : CofiniteGenerated n) : ℕ :=
  (semigroupGaps n hc).sup id

theorem gap_le_actualFrobenius (n : ι → ℕ) (hc : CofiniteGenerated n)
    {g : ℕ} (hg : ¬ Generated n g) : g ≤ actualFrobenius n hc := by
  exact Finset.le_sup (f := id) ((mem_semigroupGaps n hc g).mpr hg)

theorem actualFrobenius_not_generated (n : ι → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) : ¬ Generated n (actualFrobenius n hc) := by
  classical
  have hne : (semigroupGaps n hc).Nonempty := by
    obtain ⟨g, hg⟩ := hgap
    exact ⟨g, (mem_semigroupGaps n hc g).mpr hg⟩
  have heq : actualFrobenius n hc = (semigroupGaps n hc).max' hne := by
    apply Nat.le_antisymm
    · exact Finset.sup_le fun g hg => Finset.le_max' _ g hg
    · exact Finset.le_sup (f := id) (Finset.max'_mem _ hne)
  apply (mem_semigroupGaps n hc _).mp
  rw [heq]
  exact Finset.max'_mem _ hne

theorem generated_of_actualFrobenius_lt (n : ι → ℕ) (hc : CofiniteGenerated n)
    {d : ℕ} (hd : actualFrobenius n hc < d) : Generated n d := by
  by_contra hnot
  exact (Nat.not_le_of_gt hd) (gap_le_actualFrobenius n hc hnot)

theorem actualFrobenius_pos (n : ι → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) : 0 < actualFrobenius n hc := by
  have hnot := actualFrobenius_not_generated n hc hgap
  by_contra hzero
  have heq : actualFrobenius n hc = 0 := by omega
  rw [heq] at hnot
  exact hnot (generated_zero n)

theorem generated_nat_mul {n : ι → ℕ} {m : ℕ} (hm : Generated n m) (k : ℕ) :
    Generated n (k * m) := by
  induction k with
  | zero => simpa using generated_zero n
  | succ k ih => simpa [Nat.succ_mul] using generated_add ih hm

/-- Minimality with at least two generators excludes a generator of value one. -/
theorem two_le_minimal_generator [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hminimal : MinimalGenerators n) (i : ι) : 2 ≤ n i := by
  classical
  by_contra hsmall
  have hi : n i = 1 := by have := hn i; omega
  obtain ⟨j, hji⟩ := exists_ne i
  apply hminimal j
  refine ⟨Pi.single i (n j), ?_, ?_⟩
  · simp [Pi.single_eq_of_ne hji]
  · rw [weight_single, hi, mul_one]

theorem one_not_generated_of_minimal [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hminimal : MinimalGenerators n) : ¬ Generated n 1 := by
  classical
  rintro ⟨u, hu⟩
  have hex : ∃ i, 0 < u i := by
    by_contra! hall
    have hu0 : u = 0 := by
      funext i
      change u i = 0
      have := hall i
      omega
    subst u
    simp at hu
  obtain ⟨i, hi⟩ := hex
  have hni := two_le_minimal_generator n hn hminimal i
  have hle : u i * n i ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (f := fun j => u j * n j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hle' : n i ≤ u i * n i := by
    nlinarith
  omega

/-- The ordinary gap-complement definition of a symmetric numerical semigroup. -/
def StandardSymmetric (n : ι → ℕ) (hc : CofiniteGenerated n) : Prop :=
  ∀ g, g ≤ actualFrobenius n hc →
    (¬ Generated n g ↔ Generated n (actualFrobenius n hc - g))

/-- Actual Apéry complementation at its actual maximum `F + m`. -/
def AperyComplements (n : ι → ℕ) (hc : CofiniteGenerated n) (m : ℕ) : Prop :=
  ∀ a, AperyMembership n m a →
    AperyMembership n m (actualFrobenius n hc + m - a)

theorem actualFrobenius_add_mem_apery (n : ι → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) {m : ℕ} (hmpos : 0 < m) :
    AperyMembership n m (actualFrobenius n hc + m) := by
  constructor
  · exact generated_of_actualFrobenius_lt n hc (by omega)
  · rintro ⟨_, h⟩
    have hF := actualFrobenius_not_generated n hc hgap
    exact hF (by simpa using h)

theorem apery_le_actualFrobenius_add (n : ι → ℕ) (hc : CofiniteGenerated n)
    {m a : ℕ} (ha : AperyMembership n m a) : a ≤ actualFrobenius n hc + m := by
  by_contra hnot
  have hma : m ≤ a := by omega
  have hgen : Generated n (a - m) :=
    generated_of_actualFrobenius_lt n hc (by omega)
  exact ha.2 ⟨hma, hgen⟩

theorem actualFrobenius_add_isGreatest_apery (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    {m : ℕ} (hmpos : 0 < m) :
    IsGreatest {a | AperyMembership n m a} (actualFrobenius n hc + m) := by
  exact ⟨actualFrobenius_add_mem_apery n hc hgap hmpos,
    fun _ ha => apery_le_actualFrobenius_add n hc ha⟩

theorem standardSymmetric_implies_aperyComplements (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hsym : StandardSymmetric n hc) {m : ℕ} (_hmpos : 0 < m)
    (_hm : Generated n m) : AperyComplements n hc m := by
  intro a ha
  have hbound := apery_le_actualFrobenius_add n hc ha
  have hgen : Generated n (actualFrobenius n hc + m - a) := by
    by_cases hma : m ≤ a
    · have hnot : ¬ Generated n (a - m) := fun h => ha.2 ⟨hma, h⟩
      have hsub : a - m ≤ actualFrobenius n hc := by omega
      have h := (hsym (a - m) hsub).mp hnot
      convert h using 1; omega
    · exact generated_of_actualFrobenius_lt n hc (by omega)
  refine ⟨hgen, ?_⟩
  rintro ⟨hle, hsub⟩
  have hsum := generated_add ha.1 hsub
  have hF : Generated n (actualFrobenius n hc) := by
    convert hsum using 1; omega
  exact actualFrobenius_not_generated n hc hgap hF

theorem aperyComplements_implies_standardSymmetric (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    {m : ℕ} (hmpos : 0 < m) (hm : Generated n m)
    (hcomp : AperyComplements n hc m) : StandardSymmetric n hc := by
  classical
  intro g hgF
  constructor
  · intro hnot
    have hex : ∃ k : ℕ, Generated n (g + k * m) := by
      refine ⟨actualFrobenius n hc + 1, generated_of_actualFrobenius_lt n hc ?_⟩
      have hmul : actualFrobenius n hc + 1 ≤ (actualFrobenius n hc + 1) * m :=
        Nat.le_mul_of_pos_right _ hmpos
      omega
    have hgen := Nat.find_spec hex
    have hkpos : 0 < Nat.find hex := by
      by_contra hz
      have heq : Nat.find hex = 0 := by omega
      exact hnot (by simpa [heq] using hgen)
    obtain ⟨l, hl⟩ : ∃ l : ℕ, Nat.find hex = l + 1 :=
      ⟨Nat.find hex - 1, by omega⟩
    have hprev : ¬ Generated n (g + l * m) := by
      intro hp
      have hle := Nat.find_min' hex hp
      omega
    have haper : AperyMembership n m (g + (l + 1) * m) := by
      constructor
      · simpa [hl] using hgen
      · rintro ⟨_, hsub⟩
        apply hprev
        convert hsub using 1; simp only [Nat.add_mul, one_mul] at *; omega
    have hbound := apery_le_actualFrobenius_add n hc haper
    have hmirror := (hcomp _ haper).1
    have hsum := generated_add hmirror (generated_nat_mul hm l)
    convert hsum using 1; simp only [Nat.add_mul, one_mul] at *; omega
  · intro hmirror hg
    have hsum := generated_add hg hmirror
    have hF : Generated n (actualFrobenius n hc) := by
      convert hsum using 1; omega
    exact actualFrobenius_not_generated n hc hgap hF

/-- The usual finite-gap symmetry and actual Apéry complementation are
equivalent for any positive member of the actual semigroup. -/
theorem standardSymmetric_iff_aperyComplements (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    {m : ℕ} (hmpos : 0 < m) (hm : Generated n m) :
    StandardSymmetric n hc ↔ AperyComplements n hc m := by
  exact ⟨fun h => standardSymmetric_implies_aperyComplements n hc hgap h hmpos hm,
    aperyComplements_implies_standardSymmetric n hc hgap hmpos hm⟩

/-- Equivalent standard convention: exactly one of `g,F-g` is generated. -/
theorem standardSymmetric_iff_generated_complement (n : ι → ℕ)
    (hc : CofiniteGenerated n) :
    StandardSymmetric n hc ↔
      ∀ g, g ≤ actualFrobenius n hc →
        (Generated n g ↔ ¬ Generated n (actualFrobenius n hc - g)) := by
  classical
  constructor
  · intro h g hg
    have h' := h g hg
    tauto
  · intro h g hg
    have h' := h g hg
    tauto

/-- This is the exact polynomial-degree complement formulation used by
`E4.Main`, now bridged to ordinary numerical-semigroup symmetry. -/
theorem aperyComplements_transfer (n : ι → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) {m t : ℕ}
    (hmpos : 0 < m) (hm : Generated n m) (htpos : 0 < t) (ht : Generated n t)
    (hcomp : AperyComplements n hc m) : AperyComplements n hc t := by
  have hsym := aperyComplements_implies_standardSymmetric n hc hgap hmpos hm hcomp
  exact standardSymmetric_implies_aperyComplements n hc hgap hsym htpos ht

def SemigroupLe (n : ι → ℕ) (a b : ℕ) : Prop :=
  ∃ s, Generated n s ∧ b = a + s

theorem semigroupLe_refl (n : ι → ℕ) (a : ℕ) : SemigroupLe n a a := by
  exact ⟨0, generated_zero n, by omega⟩

theorem semigroupLe_trans (n : ι → ℕ) {a b c : ℕ}
    (hab : SemigroupLe n a b) (hbc : SemigroupLe n b c) : SemigroupLe n a c := by
  obtain ⟨s, hs, hab⟩ := hab
  obtain ⟨t, ht, hbc⟩ := hbc
  exact ⟨s + t, generated_add hs ht, by omega⟩

theorem semigroupLe_le (n : ι → ℕ) {a b : ℕ} (h : SemigroupLe n a b) : a ≤ b := by
  obtain ⟨s, _, hs⟩ := h
  omega

/-- Maximality in the actual Apéry set for the semigroup divisibility order. -/
def AperyMaximal (n : ι → ℕ) (m a : ℕ) : Prop :=
  AperyMembership n m a ∧
    ∀ b, AperyMembership n m b → SemigroupLe n a b → b = a

theorem actualFrobenius_add_aperyMaximal (n : ι → ℕ) (hc : CofiniteGenerated n)
    (hgap : ∃ g, ¬ Generated n g) {m : ℕ} (hmpos : 0 < m) :
    AperyMaximal n m (actualFrobenius n hc + m) := by
  refine ⟨actualFrobenius_add_mem_apery n hc hgap hmpos, ?_⟩
  intro b hb hle
  have hb' := apery_le_actualFrobenius_add n hc hb
  have hle' := semigroupLe_le n hle
  omega

theorem apery_semigroupLe_top_of_symmetric (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hsym : StandardSymmetric n hc) {m a : ℕ} (hmpos : 0 < m)
    (hm : Generated n m) (ha : AperyMembership n m a) :
    SemigroupLe n a (actualFrobenius n hc + m) := by
  have hb := (standardSymmetric_implies_aperyComplements n hc hgap hsym hmpos hm a ha).1
  have hbound := apery_le_actualFrobenius_add n hc ha
  exact ⟨actualFrobenius n hc + m - a, hb, by omega⟩

/-- A symmetric numerical semigroup has exactly one maximal Apéry element
for its actual semigroup order, namely `F+m`. -/
theorem aperyMaximal_iff_eq_top_of_symmetric (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hsym : StandardSymmetric n hc) {m a : ℕ} (hmpos : 0 < m)
    (hm : Generated n m) :
    AperyMaximal n m a ↔ a = actualFrobenius n hc + m := by
  constructor
  · intro ha
    have hle := apery_semigroupLe_top_of_symmetric n hc hgap hsym hmpos hm ha.1
    exact (ha.2 _ (actualFrobenius_add_mem_apery n hc hgap hmpos) hle).symm
  · intro heq
    rw [heq]
    exact actualFrobenius_add_aperyMaximal n hc hgap hmpos

theorem exists_unique_aperyMaximal_of_symmetric (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hsym : StandardSymmetric n hc) {m : ℕ} (hmpos : 0 < m)
    (hm : Generated n m) : ∃! a, AperyMaximal n m a := by
  refine ⟨actualFrobenius n hc + m,
    actualFrobenius_add_aperyMaximal n hc hgap hmpos, ?_⟩
  intro a ha
  exact (aperyMaximal_iff_eq_top_of_symmetric n hc hgap hsym hmpos hm).mp ha

/-- Divisors in the actual semigroup of an Apéry element are again Apéry. -/
theorem apery_of_generated_semigroupLe (n : ι → ℕ) {m a b : ℕ}
    (ha : AperyMembership n m a) (hb : Generated n b)
    (hba : SemigroupLe n b a) : AperyMembership n m b := by
  obtain ⟨s, hs, hEq⟩ := hba
  refine ⟨hb, ?_⟩
  rintro ⟨hmb, hsub⟩
  apply ha.2
  refine ⟨by omega, ?_⟩
  have h := generated_add hsub hs
  convert h using 1; omega

/-- Every member of the finite actual Apéry set lies below an element maximal
for the actual semigroup order; this does not assume symmetry. -/
theorem exists_aperyMaximal_above (n : ι → ℕ) (hc : CofiniteGenerated n)
    {m a : ℕ} (ha : AperyMembership n m a) :
    ∃ b, AperyMaximal n m b ∧ SemigroupLe n a b := by
  classical
  let U := (aperyFinset n hc m).filter (SemigroupLe n a)
  have haU : a ∈ U := by
    exact Finset.mem_filter.mpr ⟨(mem_aperyFinset n hc m a).mpr ha,
      semigroupLe_refl n a⟩
  have hne : U.Nonempty := ⟨a, haU⟩
  let b := U.max' hne
  have hbU : b ∈ U := Finset.max'_mem U hne
  obtain ⟨hbA, hab⟩ := Finset.mem_filter.mp hbU
  refine ⟨b, ⟨(mem_aperyFinset n hc m b).mp hbA, ?_⟩, hab⟩
  intro c hcA hbc
  have hcU : c ∈ U := by
    exact Finset.mem_filter.mpr ⟨(mem_aperyFinset n hc m c).mpr hcA,
      semigroupLe_trans n hab hbc⟩
  have hcb : c ≤ b := Finset.le_max' U c hcU
  have hbc' := semigroupLe_le n hbc
  omega

theorem aperyComplements_of_unique_aperyMaximal (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    {m : ℕ} (hmpos : 0 < m) (hunique : ∃! a, AperyMaximal n m a) :
    AperyComplements n hc m := by
  obtain ⟨b, _, hbuniq⟩ := hunique
  have htop : actualFrobenius n hc + m = b :=
    hbuniq _ (actualFrobenius_add_aperyMaximal n hc hgap hmpos)
  intro a ha
  obtain ⟨c, hcmax, hac⟩ := exists_aperyMaximal_above n hc ha
  have hceq : c = actualFrobenius n hc + m := (hbuniq c hcmax).trans htop.symm
  obtain ⟨s, hs, hsum⟩ := hac
  have hbound : a ≤ actualFrobenius n hc + m := by omega
  have hgen : Generated n (actualFrobenius n hc + m - a) := by
    convert hs using 1; omega
  refine ⟨hgen, ?_⟩
  rintro ⟨hle, hsub⟩
  have hadd := generated_add ha.1 hsub
  apply actualFrobenius_not_generated n hc hgap
  convert hadd using 1; omega

/-- Intrinsic symmetry is equivalent to having exactly one maximal member
of the actual Apéry set in the semigroup divisibility order. -/
theorem standardSymmetric_iff_unique_aperyMaximal (n : ι → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    {m : ℕ} (hmpos : 0 < m) (hm : Generated n m) :
    StandardSymmetric n hc ↔ ∃! a, AperyMaximal n m a := by
  constructor
  · intro hsym
    exact exists_unique_aperyMaximal_of_symmetric n hc hgap hsym hmpos hm
  · intro huniq
    exact aperyComplements_implies_standardSymmetric n hc hgap hmpos hm
      (aperyComplements_of_unique_aperyMaximal n hc hgap hmpos huniq)

end E4.Classification
