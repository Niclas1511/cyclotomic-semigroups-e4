import CyclotomicE4.Numerator

/-! Bounding the top degree directly using a factorization in the Apéry set. -/
namespace CyclotomicE4

namespace BresinskyData

variable (p : BresinskyData)

private theorem replace_subvector {m : ℕ} {u v w : Fin 4 → ℕ}
    (hu : u ∈ fiber p.n m) (hle : v ≤ u) (hd : weightedDegree p.n v = weightedDegree p.n w) :
    u - v + w ∈ fiber p.n m := by
  change weightedDegree p.n u = m at hu
  change weightedDegree p.n (u - v + w) = m
  have he : u - v + v = u := by
    funext i
    exact Nat.sub_add_cancel (hle i)
  rw [weightedDegree_add, ← hd, ← weightedDegree_add, he, hu]

private theorem subvector_forbidden {m : ℕ} {u v w : Fin 4 → ℕ}
    (hu : u ∈ fiber p.n m) (hd : weightedDegree p.n v = weightedDegree p.n w)
    (hzero : ∀ s ∈ fiber p.n m, s 0 = 0) (hw : 0 < w 0) :
    ¬ v ≤ u := by
  intro hle
  have h := hzero _ (p.replace_subvector hu hle hd)
  have h' : (u 0 - v 0) + w 0 = 0 := h
  omega

private theorem exists_apery_factorization (M : NumericalSemigroup) (hgen : Generates M p.n) :
    ∃ u ∈ fiber p.n (conductor M + p.n 0 - 1),
      ∀ v ∈ fiber p.n (conductor M + p.n 0 - 1), v 0 = 0 := by
  have hp := p.n_pos 0
  let m := conductor M + p.n 0 - 1
  have hm : conductor M ≤ m := by dsimp [m]; omega
  obtain ⟨u, hu⟩ := (hgen m).mp (mem_of_conductor_le M hm)
  refine ⟨u, hu, fun v hv => ?_⟩
  by_contra! hn
  let e : Fin 4 → ℕ := Pi.single 0 1
  have he : e ≤ v := by
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [e] using (Nat.one_le_iff_ne_zero.mpr hn)
    · simp [e, Pi.single_eq_of_ne hi]
  have hd : weightedDegree p.n e = p.n 0 := by
    simp [weightedDegree, Fin.sum_univ_four, e]
  have hadd : v - e + e = v := by
    funext i
    exact Nat.sub_add_cancel (he i)
  change weightedDegree p.n v = m at hv
  rw [← hadd, weightedDegree_add, hd] at hv
  have hr : weightedDegree p.n (v - e) = conductor M - 1 := by
    dsimp [m] at hv
    omega
  have hc : 0 < conductor M := by dsimp [m] at hv; omega
  exact conductor_sub_one_not_mem M hc ((hgen _).mpr ⟨v - e, hr⟩)

private theorem exists_apery_factorization_small_w {m : ℕ} (hm : (fiber p.n m).Nonempty) :
    ∃ u ∈ fiber p.n m, u 3 < p.a 3 + p.b 3 := by
  classical
  let P (k : ℕ) := ∃ u ∈ fiber p.n m, u 3 = k
  have he : ∃ k, P k := by
    obtain ⟨u, hu⟩ := hm
    exact ⟨u 3, u, hu, rfl⟩
  obtain ⟨u, hu, heq⟩ := Nat.find_spec he
  refine ⟨u, hu, ?_⟩
  by_contra! hcontr
  have hle : p.left 3 ≤ u := by
    intro i
    fin_cases i <;> simp [leftExponents, hcontr]
  let v := u - p.left 3 + p.right 3
  have hv : v ∈ fiber p.n m := p.replace_subvector hu hle (p.homogeneous 3)
  have hlt : v 3 < u 3 := by
    have hpos := p.a_pos 3
    change u 3 - (p.a 3 + p.b 3) + 0 < u 3
    omega
  exact (not_lt_of_ge (heq ▸ Nat.find_min' he (show P (v 3) from ⟨v, hv, rfl⟩))) hlt

/-- Bounding the numerator degree by the fifth relation degree plus the four-cycle
degree only needs the Apéry fiber at the largest gap plus the first generator. -/
theorem hilbertNumerator_degree_le_fifth_add_cycle (M : NumericalSemigroup)
    (hgen : Generates M p.n) :
    (hilbertNumerator M p.n).natDegree ≤ p.degree 4 + p.cycleDegree := by
  let m := conductor M + p.n 0 - 1
  obtain ⟨w, hw, hzero⟩ := p.exists_apery_factorization M hgen
  obtain ⟨u, hu, hwsmall⟩ := p.exists_apery_factorization_small_w ⟨w, hw⟩
  have hu0 : u 0 = 0 := hzero u hu
  have hy : u 1 < p.a 1 + p.b 1 := by
    by_contra! h
    apply p.subvector_forbidden hu (p.homogeneous 1) hzero (by simpa [rightExponents] using p.a_pos 0)
    intro i
    fin_cases i <;> simp [leftExponents, h]
  have hz : u 2 < p.a 2 + p.b 2 := by
    by_contra! h
    apply p.subvector_forbidden hu (p.homogeneous 2) hzero (by simpa [rightExponents] using p.b_pos 0)
    intro i
    fin_cases i <;> simp [leftExponents, h]
  have hdegree : (hilbertNumerator M p.n).natDegree = m + p.n 1 + p.n 2 + p.n 3 := by
    have h := hilbertNumerator_degree M p.n p.n_pos
    rw [Fin.sum_univ_four] at h
    unfold frobeniusNumber at h
    have hp := p.n_pos 0
    dsimp [m]
    omega
  change weightedDegree p.n u = m at hu
  have hA (i : Fin 4) {a b : ℕ} (h : a < b) : a * p.n i + p.n i ≤ b * p.n i := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h
  have h0 := p.homogeneous 0
  have h1 := p.homogeneous 1
  have h2 := p.homogeneous 2
  have h3 := p.homogeneous 3
  have h4 := p.homogeneous 4
  rw [hdegree, ← hu]
  have hleft : weightedDegree p.n u = u 1 * p.n 1 + u 2 * p.n 2 + u 3 * p.n 3 := by
    simp [weightedDegree, Fin.sum_univ_four, hu0]
  have hright : p.degree 4 + p.cycleDegree =
      (p.a 0 * p.n 0 + p.a 2 * p.n 2) + ((p.a 0 + p.b 0) * p.n 0 + p.b 3 * p.n 3) := by
    simp [BresinskyData.degree, cycleDegree, cycleMonomial, leftExponents,
      weightedDegree, Fin.sum_univ_four]
  rw [hleft, hright]
  simp only [add_mul]
  simp [weightedDegree, leftExponents, rightExponents, Fin.sum_univ_four, add_mul] at h0 h1 h2 h3 h4
  by_cases hsmall : u 3 < p.a 3
  · have hy' := hA 1 hy
    have hz' := hA 2 hz
    have hw' := hA 3 hsmall
    simp only [add_mul] at hy' hz'
    omega
  · have hzsmall : u 2 < p.b 2 := by
      by_contra! h
      apply p.subvector_forbidden hu (p.homogeneous 0).symm hzero
        (by simpa [leftExponents] using Nat.add_pos_left (p.a_pos 0) (p.b 0))
      intro i
      have hwle : p.a 3 ≤ u 3 := by omega
      fin_cases i <;> simp [rightExponents, h, hwle]
    have hysmall : u 1 < p.a 1 := by
      by_contra! h
      apply p.subvector_forbidden hu (p.homogeneous 4).symm hzero
        (by simpa [leftExponents] using p.a_pos 0)
      intro i
      have hwle : p.a 3 ≤ u 3 := by omega
      fin_cases i <;> simp [rightExponents, h, hwle]
    have hy' := hA 1 hysmall
    have hz' := hA 2 hzsmall
    have hw' := hA 3 hwsmall
    simp only [add_mul] at hw'
    omega

end BresinskyData
end CyclotomicE4
