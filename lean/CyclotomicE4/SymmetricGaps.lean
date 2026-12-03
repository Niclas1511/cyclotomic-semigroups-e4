import CyclotomicE4.Numerator
import CyclotomicE4.Symmetry

/-! Frobenius reflection for a semigroup with palindromic semigroup polynomial. -/

namespace CyclotomicE4

open Polynomial

/-- For a symmetric semigroup, among each pair `m` and `F - m` below the conductor,
exactly one belongs to the semigroup. -/
theorem NumericalSemigroup.IsSymmetric.mem_iff_sub_not_mem {M : NumericalSemigroup}
    (hsym : M.IsSymmetric) {m : ℕ} (hm : m < conductor M) :
    m ∈ M.toAddSubmonoid ↔ conductor M - 1 - m ∉ M.toAddSubmonoid := by
  classical
  let s := M.finite_gaps.toFinset
  let F := conductor M - 1
  let G : Polynomial ℤ := ∑ j ∈ s, X ^ j
  have hc : conductor M = 1 + F := by
    dsimp [F]
    omega
  have hcoeff (j : ℕ) : G.coeff j = if j ∈ s then 1 else 0 := by
    simp [G, Polynomial.finsetSum_coeff, coeff_X_pow]
  have hGdeg : G.natDegree = F := gap_sum_natDegree M (Nat.zero_lt_of_lt hm)
  have hXdeg : (1 - X : Polynomial ℤ).natDegree = 1 := by
    rw [← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C]
  have hXnz : (1 - X : Polynomial ℤ) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hXdeg
    omega
  have hP : M.semigroupPolynomial = 1 - (1 - X) * G := rfl
  have hXreflect : (1 - X : Polynomial ℤ).reflect 1 = X - 1 := by
    simp
  rw [NumericalSemigroup.IsSymmetric, Polynomial.reverse, semigroupPolynomial_natDegree, hc, hP, reflect_sub,
    reflect_one, reflect_mul _ _ hXdeg.le hGdeg.le, hXreflect] at hsym
  let H : Polynomial ℤ := ∑ j ∈ Finset.range (1 + F), X ^ j
  have hH : H * (X - 1) = X ^ (1 + F) - 1 := geom_sum_mul X (1 + F)
  have hgapSum : G + G.reflect F = H := by
    apply mul_left_cancel₀ hXnz
    linear_combination hsym + hH
  have hmF : m ≤ F := by omega
  have hmemRange : m ∈ Finset.range (1 + F) := Finset.mem_range.mpr (by omega)
  have hHCoeff : H.coeff m = 1 := by
    simp [H, Polynomial.finsetSum_coeff, coeff_X_pow, hmemRange]
  have hcompare := congrArg (fun p : Polynomial ℤ => p.coeff m) hgapSum
  simp only [coeff_add, coeff_reflect, revAt_le hmF, hcoeff, hHCoeff, s,
    Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hcompare
  change m ∈ M.toAddSubmonoid ↔ F - m ∉ M.toAddSubmonoid
  by_cases h₁ : m ∈ M.toAddSubmonoid <;> by_cases h₂ : F - m ∈ M.toAddSubmonoid <;>
    (norm_num [h₁, h₂] at hcompare <;> simp [h₁, h₂])

end CyclotomicE4
