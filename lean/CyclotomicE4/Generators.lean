import CyclotomicE4.Numerator

/-! Numbering the generators and expressing semigroup elements in the numbered generators. -/

namespace CyclotomicE4

private theorem isAddUnit_iff_zero {M : AddSubmonoid ℕ} (a : M) :
    IsAddUnit a ↔ a = 0 := by
  constructor
  · intro ha
    exact Subtype.ext (Nat.isAddUnit_iff.mp (ha.map M.subtype))
  · rintro rfl
    exact isAddUnit_zero

/-- An enumeration of the minimal generators generates the semigroup. -/
theorem NumberedGenerators.generates {M : NumericalSemigroup} {n : Fin 4 → ℕ}
    (h : NumberedGenerators M n) : Generates M n := by
  classical
  obtain ⟨e, he⟩ := h
  have represented (m : ℕ) (hm : m ∈ M.toAddSubmonoid) : (fiber n m).Nonempty := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hmzero : m = 0
      · exact ⟨0, by simp [fiber, weightedDegree, hmzero]⟩
      let z : M.toAddSubmonoid := ⟨m, hm⟩
      by_cases hz : AddIrreducible z
      · let i := e.symm ⟨z, hz⟩
        have hni : n i = m := by rw [he i, Equiv.apply_symm_apply]
        let u : Fin 4 → ℕ := Pi.single i 1
        refine ⟨u, ?_⟩
        change (∑ j, u j * n j) = m
        rw [Finset.sum_eq_single i]
        · simp [u, hni]
        · intro j _ hji
          simp [u, Pi.single_eq_of_ne hji]
        · simp
      · have hsplit : ∃ a b : M.toAddSubmonoid, z = a + b ∧ a ≠ 0 ∧ b ≠ 0 := by
          by_contra! hsplit
          apply hz
          refine ⟨fun hunit => hmzero (congrArg Subtype.val ((isAddUnit_iff_zero z).mp hunit)), ?_⟩
          intro a b hab
          by_cases ha : a = 0
          · exact Or.inl ((isAddUnit_iff_zero a).mpr ha)
          · exact Or.inr ((isAddUnit_iff_zero b).mpr (hsplit a b hab ha))
        obtain ⟨a, b, hab, ha, hb⟩ := hsplit
        have hsum : m = a.val + b.val := congrArg Subtype.val hab
        have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha (Subtype.ext h0))
        have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (fun h0 => hb (Subtype.ext h0))
        obtain ⟨u, hu⟩ := ih a.val (by omega) a.property
        obtain ⟨v, hv⟩ := ih b.val (by omega) b.property
        change weightedDegree n u = a.val at hu
        change weightedDegree n v = b.val at hv
        refine ⟨u + v, ?_⟩
        change weightedDegree n (u + v) = m
        simp only [weightedDegree, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hu hv ⊢
        omega
  intro m
  refine ⟨represented m, ?_⟩
  rintro ⟨u, hu⟩
  change weightedDegree n u = m at hu
  rw [← hu, weightedDegree]
  apply M.toAddSubmonoid.sum_mem
  intro i _
  rw [he i]
  simpa only [nsmul_eq_mul, Nat.cast_id] using
    M.toAddSubmonoid.nsmul_mem (e i).val.property (u i)

/-- A numerical semigroup of embedding dimension four has a numbering of its generators. -/
theorem exists_numberedGenerators {M : NumericalSemigroup} (h : M.embeddingDimension = 4) :
    ∃ n : Fin 4 → ℕ, NumberedGenerators M n := by
  have hc : Nat.card M.MinimalGenerator ≠ 0 := by
    change Nat.card M.MinimalGenerator = 4 at h
    omega
  let e : Fin 4 ≃ M.MinimalGenerator := (finCongr h.symm).trans
    (Nat.equivFinOfCardPos hc).symm
  exact ⟨fun i => (e i).val.val, e, fun _ => rfl⟩

end CyclotomicE4
