import CyclotomicE4.Numerator

namespace CyclotomicE4

theorem multipleFactorizations_add_of_fiber_nonempty (n : Fin 4 → ℕ) {a b : ℕ}
    (ha : a ∈ multipleFactorizations n) (hb : (fiber n b).Nonempty) :
    a + b ∈ multipleFactorizations n := by
  obtain ⟨u, hu, v, hv, huv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  exact ⟨u + w, (weightedDegree_add n u w).trans (congrArg₂ (· + ·) hu hw),
    v + w, (weightedDegree_add n v w).trans (congrArg₂ (· + ·) hv hw),
    fun he => huv (add_right_cancel he)⟩

theorem multipleFactorizations_pos (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) {m : ℕ}
    (hm : m ∈ multipleFactorizations n) : 0 < m := by
  obtain ⟨u, hu, v, hv, huv⟩ := hm
  by_contra! h
  have hm0 := Nat.eq_zero_of_le_zero h
  have hzero (s : Fin 4 → ℕ) (hs : s ∈ fiber n m) (i : Fin 4) : s i = 0 := by
    have hi : s i * n i ≤ weightedDegree n s := by
      exact Finset.single_le_sum (f := fun j => s j * n j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change weightedDegree n s = m at hs
    rw [hs, hm0] at hi
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hi)).resolve_right (hn i).ne'
  exact huv (funext fun i => (hzero u hu i).trans (hzero v hv i).symm)

end CyclotomicE4
