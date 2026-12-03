import CyclotomicE4.Generators
import CyclotomicE4.BresinskyProof.E4.Classification.Symmetry

/-! Transport between intrinsic minimal generators and numbered generators
in the Bresinsky classification. -/

namespace CyclotomicE4.NumberedGenerators

variable {M : NumericalSemigroup} {n : Fin 4 → ℕ}

theorem positive (h : NumberedGenerators M n) (i : Fin 4) : 0 < n i := by
  obtain ⟨e, he⟩ := h
  rw [he i]
  apply Nat.pos_of_ne_zero
  intro hz
  have hzero : (e i).val = 0 := Subtype.ext hz
  exact (e i).property.not_isAddUnit (hzero ▸ isAddUnit_zero)

theorem reindex (h : NumberedGenerators M n) (e : Fin 4 ≃ Fin 4) :
    NumberedGenerators M (fun i => n (e i)) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨e.trans g, fun i => hg (e i)⟩

theorem archiveMinimal (h : NumberedGenerators M n) : Cyclotomic.MinimalGenerators n := by
  classical
  have hgen := h.generates
  have hn := h.positive
  obtain ⟨e, he⟩ := h
  intro i
  rintro ⟨u, hui, hu⟩
  change weightedDegree n u = n i at hu
  have hsome : ∃ j, 0 < u j := by
    by_contra! hnone
    have hzero : u = 0 := by
      funext j
      exact Nat.eq_zero_of_le_zero (hnone j)
    rw [hzero] at hu
    exact (hn i).ne' (by simpa [weightedDegree] using hu.symm)
  obtain ⟨j, huj⟩ := hsome
  let v := u - Pi.single j (1 : ℕ)
  have huv : u = Pi.single j 1 + v := by
    funext k
    change u k = (Pi.single j (1 : ℕ) : Fin 4 → ℕ) k +
      (u k - (Pi.single j (1 : ℕ) : Fin 4 → ℕ) k)
    by_cases hjk : k = j
    · subst k
      simpa only [Pi.single_eq_same] using (Nat.add_sub_of_le huj).symm
    · simp [Pi.single_eq_of_ne hjk]
  have hs : weightedDegree n (Pi.single j 1) = n j := by
    simp [weightedDegree, Pi.single_apply]
  rw [huv, weightedDegree_add, hs] at hu
  have hv : weightedDegree n v ∈ M.toAddSubmonoid :=
    (hgen _).mpr ⟨v, rfl⟩
  let w : M.toAddSubmonoid := ⟨weightedDegree n v, hv⟩
  have hsum : (e i).val = (e j).val + w := by
    apply Subtype.ext
    change (e i).val.val = (e j).val.val + weightedDegree n v
    rw [← he i, ← he j, hu]
  have hsunit := (e i).property.isAddUnit_or_isAddUnit hsum
  have hjunit : ¬ IsAddUnit (e j).val := (e j).property.not_isAddUnit
  have hwzero : weightedDegree n v = 0 :=
    Nat.isAddUnit_iff.mp ((hsunit.resolve_left hjunit).map M.toAddSubmonoid.subtype)
  have hij : i = j := by
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [← he i, ← he j, ← hu, hwzero, add_zero]
  exact huj.ne' (hij ▸ hui)

theorem archiveGenerated_iff_mem (h : NumberedGenerators M n) (d : ℕ) :
    Cyclotomic.Generated n d ↔ d ∈ M.toAddSubmonoid :=
  (h.generates d).symm

theorem archiveCofinite (h : NumberedGenerators M n) : Cyclotomic.CofiniteGenerated n := by
  unfold Cyclotomic.CofiniteGenerated
  simpa only [h.archiveGenerated_iff_mem] using M.finite_gaps

theorem archiveFrobenius_add_one (h : NumberedGenerators M n) :
    E4.Classification.actualFrobenius n h.archiveCofinite + 1 = conductor M := by
  classical
  open E4.Classification in
  have hgap : ∃ g, ¬ Cyclotomic.Generated n g :=
    ⟨1, one_not_generated_of_minimal n h.positive h.archiveMinimal⟩
  have hnot := actualFrobenius_not_generated n h.archiveCofinite hgap
  apply le_antisymm
  · exact Finset.le_sup (f := fun g => g + 1)
      (M.finite_gaps.mem_toFinset.mpr (by simpa only [Set.mem_setOf_eq,
        ← h.archiveGenerated_iff_mem] using hnot))
  · apply Finset.sup_le
    intro g hg
    have hng : ¬ Cyclotomic.Generated n g := by
      rw [h.archiveGenerated_iff_mem]
      exact M.finite_gaps.mem_toFinset.mp hg
    exact Nat.succ_le_succ (gap_le_actualFrobenius n h.archiveCofinite hng)

theorem archiveSymmetric (h : NumberedGenerators M n)
    (hreflect : ∀ m < conductor M,
      m ∈ M.toAddSubmonoid ↔ conductor M - 1 - m ∉ M.toAddSubmonoid) :
    E4.Classification.StandardSymmetric n h.archiveCofinite := by
  intro g hg
  have hF := h.archiveFrobenius_add_one
  have hlt : g < conductor M := by omega
  have heq : E4.Classification.actualFrobenius n h.archiveCofinite = conductor M - 1 := by omega
  rw [heq, h.archiveGenerated_iff_mem, h.archiveGenerated_iff_mem]
  simpa only [not_not] using not_congr (hreflect g hlt)

end CyclotomicE4.NumberedGenerators
