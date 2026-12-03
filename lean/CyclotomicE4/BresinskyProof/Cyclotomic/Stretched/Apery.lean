module

public import CyclotomicE4.BresinskyProof.Cyclotomic.Stretched.Definitions

/-! The actual Apéry set consists of the least generated representative of each residue. -/

@[expose] public section

namespace Cyclotomic.Stretched

variable {ι : Type*} [Fintype ι]

/-- Membership in `Ap(S,m)`, with the negative-degree boundary stated explicitly. -/
def AperyMembership (n : ι → ℕ) (m d : ℕ) : Prop :=
  Generated n d ∧ ¬ (m ≤ d ∧ Generated n (d - m))

/-- A finite container for the actual Apéry set, formed from small degrees and shifted gaps. -/
noncomputable def aperyContainer
    (n : ι → ℕ) (hcofinite : CofiniteGenerated n) (m : ℕ) : Finset ℕ :=
  Finset.range m ∪ (semigroupGaps n hcofinite).image (fun g => g + m)

/-- The actual Apéry set, obtained by filtering a proved finite container. -/
noncomputable def aperyFinset
    (n : ι → ℕ) (hcofinite : CofiniteGenerated n) (m : ℕ) : Finset ℕ := by
  classical
  exact (aperyContainer n hcofinite m).filter (AperyMembership n m)

@[simp]
theorem mem_aperyFinset (n : ι → ℕ) (hcofinite : CofiniteGenerated n) (m d : ℕ) :
    d ∈ aperyFinset n hcofinite m ↔ AperyMembership n m d := by
  classical
  simp only [aperyFinset, Finset.mem_filter, and_iff_right_iff_imp]
  intro hd
  by_cases hmd : m ≤ d
  · have hgap : d - m ∈ semigroupGaps n hcofinite := by
      rw [mem_semigroupGaps]
      intro hg
      exact hd.2 ⟨hmd, hg⟩
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨d - m, hgap, Nat.sub_add_cancel hmd⟩
  · apply Finset.mem_union_left
    exact Finset.mem_range.mpr (Nat.lt_of_not_ge hmd)

/-- An Apéry set with respect to a generated element has one element per residue. -/
theorem aperyFinset_card (n : ι → ℕ) (hcofinite : CofiniteGenerated n)
    (m : ℕ) (hm : Generated n m) :
    (aperyFinset n hcofinite m).card = m := by
  classical
  by_cases hm0 : m = 0
  · subst m
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have hA := (mem_aperyFinset n hcofinite 0 d).mp hd
    exact hA.2 ⟨Nat.zero_le _, by simpa using hA.1⟩
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  let residue : ↥(aperyFinset n hcofinite m) → Fin m :=
    fun d => ⟨d.val % m, Nat.mod_lt _ hmpos⟩
  have hmul (k : ℕ) : Generated n (m * k) := by
    induction k with
    | zero => simpa using generated_zero n
    | succ k ih => simpa only [Nat.mul_succ] using generated_add ih hm
  have aux {a b : ℕ} (ha : AperyMembership n m a) (hb : AperyMembership n m b)
      (heq : a % m = b % m) (hab : a < b) : False := by
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab.le).mp heq
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show k ≠ 0 from fun h => by simp [h] at hk; omega)
    rw [Nat.mul_succ] at hk
    have hsub : b - m = a + m * j := by omega
    exact hb.2 ⟨by omega, hsub ▸ generated_add ha.1 (hmul j)⟩
  have hinj : Function.Injective residue := by
    intro a b heq
    have hmod : a.val % m = b.val % m := congrArg Fin.val heq
    have ha := (mem_aperyFinset n hcofinite m a.val).mp a.property
    have hb := (mem_aperyFinset n hcofinite m b.val).mp b.property
    apply Subtype.ext
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact (aux ha hb hmod h).elim
    · exact h
    · exact (aux hb ha hmod.symm h).elim
  have hsurj : Function.Surjective residue := by
    intro r
    obtain ⟨B, hB⟩ := hcofinite.bddAbove
    have hex : ∃ d, Generated n d ∧ d % m = r.val := by
      refine ⟨r.val + (B + 1) * m, ?_, ?_⟩
      · by_contra hgap
        have hle := hB (show r.val + (B + 1) * m ∈ {d | ¬ Generated n d} from hgap)
        have hlarge := Nat.le_mul_of_pos_right (B + 1) hmpos
        omega
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    let d := Nat.find hex
    have hd : Generated n d ∧ d % m = r.val := Nat.find_spec hex
    have hdA : AperyMembership n m d := by
      refine ⟨hd.1, ?_⟩
      rintro ⟨hle, hgen⟩
      have hsubmod : (d - m) % m = r.val := by
        calc
          (d - m) % m = (d - m + m) % m := (Nat.add_mod_right _ _).symm
          _ = r.val := by rw [Nat.sub_add_cancel hle, hd.2]
      have hmin : d ≤ d - m := Nat.find_min' hex ⟨hgen, hsubmod⟩
      omega
    exact ⟨⟨d, (mem_aperyFinset n hcofinite m d).mpr hdA⟩, Fin.ext hd.2⟩
  simpa using Fintype.card_congr (Equiv.ofBijective residue ⟨hinj, hsurj⟩)

end Cyclotomic.Stretched
