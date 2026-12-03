import CyclotomicE4.Definitions
import Mathlib.Algebra.Polynomial.Reverse

/-! Cyclotomicity implies symmetry as in the introduction. -/

namespace CyclotomicE4

open Polynomial

/-- Symmetry in the manuscript means that the semigroup polynomial is palindromic. -/
def NumericalSemigroup.IsSymmetric (M : NumericalSemigroup) : Prop :=
  M.semigroupPolynomial.reverse = M.semigroupPolynomial

private theorem reverse_X_pow_sub_one_int {n : ℕ} :
    ((X : Polynomial ℤ) ^ n - 1).reverse = -((X : Polynomial ℤ) ^ n - 1) := by
  have hd : ((X : Polynomial ℤ) ^ n - 1).natDegree = n := by
    simpa using (natDegree_X_pow_sub_C (R := ℤ) (n := n) (r := 1))
  rw [Polynomial.reverse, hd, reflect_sub, reflect_monomial, reflect_one,
    revAt_le le_rfl, Nat.sub_self, pow_zero, neg_sub]

private theorem reverse_geom_int {n : ℕ} :
    (∑ i ∈ Finset.range n, ((X : Polynomial ℤ) ^ i)).reverse =
      ∑ i ∈ Finset.range n, ((X : Polynomial ℤ) ^ i) := by
  let G : Polynomial ℤ := ∑ i ∈ Finset.range n, ((X : Polynomial ℤ) ^ i)
  have hG : G * (X - 1) = X ^ n - 1 := geom_sum_mul X n
  have hX : ((X : Polynomial ℤ) - 1).reverse = -((X : Polynomial ℤ) - 1) := by
    simpa using (reverse_X_pow_sub_one_int (n := 1))
  have hrev := congrArg Polynomial.reverse hG
  rw [reverse_mul_of_domain, hX, reverse_X_pow_sub_one_int, ← hG, ← mul_neg] at hrev
  exact mul_right_cancel₀ (neg_ne_zero.mpr (by simpa using X_sub_C_ne_zero (1 : ℤ))) hrev

private theorem reverse_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (h : ∀ j ∈ s, (f j).reverse = f j) :
    (∏ j ∈ s, f j).reverse = ∏ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← C_1, reverse_C]
  | insert j s hj ih =>
      rw [Finset.prod_insert hj, reverse_mul_of_domain, h j (Finset.mem_insert_self j s),
        ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- A cyclotomic polynomial of index greater than one is reciprocal. -/
theorem reverse_cyclotomic_int (n : ℕ) (hn : 1 < n) :
    (cyclotomic n ℤ).reverse = cyclotomic n ℤ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      classical
      have hp : 0 < n := by omega
      let s := n.divisors.erase 1
      have hnmem : n ∈ s := by
        exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n hp.ne'⟩
      have hprev (j : ℕ) (hj : j ∈ s.erase n) :
          (cyclotomic j ℤ).reverse = cyclotomic j ℤ := by
        have hjn := (Finset.mem_erase.mp hj).1
        have hj' := Finset.mem_erase.mp ((Finset.mem_erase.mp hj).2 : j ∈ n.divisors.erase 1)
        have hdvd := (Nat.mem_divisors.mp hj'.2).1
        exact ih j (lt_of_le_of_ne (Nat.le_of_dvd hp hdvd) hjn) (by
          have hpos := Nat.pos_of_dvd_of_pos hdvd hp
          omega)
      have hG := prod_cyclotomic_eq_geom_sum hp ℤ
      change (∏ i ∈ s, cyclotomic i ℤ) = _ at hG
      rw [← Finset.prod_erase_mul _ _ hnmem] at hG
      have hrev := congrArg Polynomial.reverse hG
      rw [reverse_mul_of_domain, reverse_finset_prod _ _ hprev, reverse_geom_int, ← hG] at hrev
      exact mul_left_cancel₀
        (Finset.prod_ne_zero_iff.mpr (fun i _ => cyclotomic_ne_zero i ℤ)) hrev

private theorem reverse_cyclotomic_list (l : List ℕ) (hl : ∀ n ∈ l, 1 < n) :
    (l.map (fun n => cyclotomic n ℤ)).prod.reverse =
      (l.map (fun n => cyclotomic n ℤ)).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, ← C_1, reverse_C]
  | cons n l ih =>
      simp only [List.map_cons, List.prod_cons, reverse_mul_of_domain]
      rw [reverse_cyclotomic_int n (hl n (List.mem_cons_self ..)),
        ih (fun j hj => hl j (List.mem_cons_of_mem n hj))]

/-- The implication recalled in the introduction. -/
theorem cyclotomic_is_symmetric (M : NumericalSemigroup) (h : M.IsCyclotomic) :
    M.IsSymmetric := by
  obtain ⟨l, hl, hfactor⟩ := h
  have hEval : M.semigroupPolynomial.eval 1 = 1 := by simp [NumericalSemigroup.semigroupPolynomial]
  rw [hfactor, eval_list_prod, List.map_map] at hEval
  have hnot : 1 ∉ l := by
    intro h1
    have hz : (0 : ℤ) ∈ l.map ((eval 1) ∘ (fun n => cyclotomic n ℤ)) :=
      List.mem_map.mpr ⟨1, h1, by simp [cyclotomic_one]⟩
    have hz' := List.prod_eq_zero hz
    exact zero_ne_one (hz'.symm.trans hEval)
  rw [NumericalSemigroup.IsSymmetric, hfactor]
  apply reverse_cyclotomic_list
  intro n hn
  have hnpos := hl n hn
  have hnneq : n ≠ 1 := fun h => hnot (h ▸ hn)
  omega

end CyclotomicE4
