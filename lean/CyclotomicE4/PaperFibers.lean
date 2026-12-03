import CyclotomicE4.Fibers
import CyclotomicE4.Numerator

/-! The fiber statements in the form used in Section 2.1 of the manuscript. -/

namespace CyclotomicE4.BresinskyData

/-- Lemma 2.2. A signed difference of distinct relation degrees is outside the semigroup. -/
theorem relation_difference_not_mem (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) {i j : Fin 5} (hij : i ≠ j) :
    ((p.degree i : ℤ) - (p.degree j : ℤ)) ∉
      (fun m : ℕ => (m : ℤ)) '' (M.toAddSubmonoid : Set ℕ) := by
  rintro ⟨m, hmM, hdiff⟩
  change (m : ℤ) = (p.degree i : ℤ) - (p.degree j : ℤ) at hdiff
  have hle : p.degree j ≤ p.degree i := by omega
  have he : m = p.degree i - p.degree j := by omega
  have hnonempty := (hgen m).mp hmM
  rw [he, p.relation_difference_empty hm hij hle] at hnonempty
  exact Set.not_nonempty_empty hnonempty

/-- Lemma 2.3. The displayed four distinct vertices form the entire labeled fiber graph. -/
theorem cycle_graph (p : BresinskyData) (hm : p.Markov) :
    fiber p.n p.cycleDegree = Set.range p.cycleMonomial ∧
      Function.Injective p.cycleMonomial ∧
      ∀ (i j : Fin 4) (r : Fin 5),
        (∃ w : Fin 4 → ℕ,
          (p.cycleMonomial i = w + p.left r ∧ p.cycleMonomial j = w + p.right r) ∨
          (p.cycleMonomial i = w + p.right r ∧ p.cycleMonomial j = w + p.left r)) ↔
        (j = i + 1 ∧ r = j.castSucc) ∨ (i = j + 1 ∧ r = i.castSucc) :=
  ⟨p.cycle_fiber hm, p.cycleMonomial_injective, p.cycle_labeled_adjacency⟩

/-- Lemma 2.4. The absolute difference between the cycle and fifth relation degrees
is outside the semigroup. -/
theorem cycle_last_difference_not_mem (p : BresinskyData) (M : NumericalSemigroup)
    (hgen : Generates M p.n) (hm : p.Markov) :
    Int.natAbs ((p.cycleDegree : ℤ) - (p.degree 4 : ℤ)) ∉ M.toAddSubmonoid := by
  have hdiff : Int.natAbs ((p.cycleDegree : ℤ) - (p.degree 4 : ℤ)) =
      max p.cycleDegree (p.degree 4) - min p.cycleDegree (p.degree 4) := by
    rcases le_total p.cycleDegree (p.degree 4) with h | h
    · rw [Int.natAbs_natCast_sub_natCast_of_le h, max_eq_right h, min_eq_left h]
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h, max_eq_left h, min_eq_right h]
  rw [hdiff]
  intro h
  have hf := (hgen _).mp h
  rw [p.cycle_last_difference_empty hm] at hf
  exact Set.not_nonempty_empty hf

end CyclotomicE4.BresinskyData
