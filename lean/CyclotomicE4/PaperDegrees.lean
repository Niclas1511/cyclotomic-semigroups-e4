import CyclotomicE4.Classification
import CyclotomicE4.HilbertResolution
import CyclotomicE4.Logarithm
import CyclotomicE4.RootSums

/-! The degree identities and inequalities for the actual Hilbert numerator. -/

namespace CyclotomicE4.BresinskyData

variable (p : BresinskyData) (M : NumericalSemigroup)

/-- Lemma 2.8. The resolution's top shift is the degree of the Hilbert numerator
and the Frobenius number plus the sum of the four generators. -/
theorem paper_topDegree_eq (hgen : Generates M p.n) (hmarkov : p.Markov) :
    p.resolutionTopDegree = (hilbertNumerator M p.n).natDegree ∧
      (p.resolutionTopDegree : ℤ) = frobeniusNumber M + ∑ i, (p.n i : ℤ) := by
  have hres := p.barucci_froberg_sahin ℂ hmarkov
  exact resolutionTopDegree_eq M p p.resolutionTopDegree hres.positive_shifts
    (bresinsky_hilbert_numerator M p hgen hres)

/-- Lemma 2.10. The five relation degrees sum to twice the resolution's top shift. -/
theorem paper_twice_topDegree (hgen : Generates M p.n) (hmarkov : p.Markov) :
    2 * p.resolutionTopDegree = ∑ i, p.degree i := by
  have hres := p.barucci_froberg_sahin ℂ hmarkov
  exact twice_topDegree M p p.resolutionTopDegree (fun i => (hres.positive_shifts i).2.le)
    (bresinsky_hilbert_numerator M p hgen hres)

/-- Lemma 2.12. The six degrees have sum of squares strictly greater than the
square of the resolution's top shift. -/
theorem paper_topDegree_sq_lt_sum (hgen : Generates M p.n) (hmarkov : p.Markov) :
    p.resolutionTopDegree ^ 2 < ∑ i : Fin 6, p.selectedDegree i ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [selectedDegree, Fin.lastCases_castSucc, Fin.lastCases_last]
  exact topDegree_sq_lt_sum p p.resolutionTopDegree (p.paper_twice_topDegree M hgen hmarkov)
    (p.cycle_difference_unique hmarkov 0).1

private theorem natAbs_degree_difference (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = max a b - min a b := by
  rcases le_total a b with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, max_eq_right h, min_eq_left h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, max_eq_left h, min_eq_right h]

/-- Lemma 2.20 in terms of the inverse roots and the absolute difference of the two degrees. -/
theorem selectedDegree_inverse_root_moments (hgen : Generates M p.n) (hmarkov : p.Markov) :
    (∀ i : Fin 5, inverseRootPowerSum (hilbertNumerator M p.n) (p.degree i : ℤ) =
      (p.degree i : ℂ)) ∧
    inverseRootPowerSum (hilbertNumerator M p.n) (p.cycleDegree : ℤ) = -(p.cycleDegree : ℂ) ∧
    ∀ i j : Fin 6, i ≠ j →
      inverseRootPowerSum (hilbertNumerator M p.n)
        (Int.natAbs ((p.selectedDegree i : ℤ) - (p.selectedDegree j : ℤ)) : ℤ) = 0 := by
  have h0 := hilbertNumerator_coeff_zero M p.n p.n_pos
  obtain ⟨hfirst, hlast, hdiff⟩ := p.selectedDegree_moments M hgen hmarkov
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · rw [← logPowerSum_eq_inverseRootPowerSum _ h0]
    exact hfirst i
  · rw [← logPowerSum_eq_inverseRootPowerSum _ h0]
    exact hlast
  · rw [← logPowerSum_eq_inverseRootPowerSum _ h0, natAbs_degree_difference]
    exact hdiff i j hij

/-- Lemma 2.23. Unit-circle roots of the actual Hilbert numerator force the
opposite inequality for the same six degrees. -/
theorem paper_sum_selectedDegree_sq_le_of_unit_roots (hgen : Generates M p.n) (hmarkov : p.Markov)
    (hunit : ∀ z, (hilbertNumerator M p.n).IsRoot z → ‖z‖ = 1) :
    (∑ i : Fin 6, p.selectedDegree i ^ 2) ≤ p.resolutionTopDegree ^ 2 := by
  let Q := hilbertNumerator M p.n
  have h0 : Q.coeff 0 = 1 := hilbertNumerator_coeff_zero M p.n p.n_pos
  obtain ⟨β, hβ, hpower⟩ := exists_unit_rootPowerSum Q h0 hunit
  have hpow (m : ℕ) : rootPowerSum β m = inverseRootPowerSum Q (m : ℤ) :=
    (hpower m).symm.trans (logPowerSum_eq_inverseRootPowerSum Q h0 m)
  obtain ⟨hfirst, hlast, hdiff⟩ := p.selectedDegree_inverse_root_moments M hgen hmarkov
  have hnorm (i : Fin 6) : ‖rootPowerSum β (p.selectedDegree i)‖ = p.selectedDegree i := by
    rw [hpow]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change ‖inverseRootPowerSum Q (p.cycleDegree : ℤ)‖ = (p.cycleDegree : ℝ)
      rw [hlast, norm_neg, Complex.norm_natCast]
    · rw [selectedDegree, Fin.lastCases_castSucc, hfirst, Complex.norm_natCast]
  rw [(p.paper_topDegree_eq M hgen hmarkov).1]
  exact sum_degree_sq_le β hβ p.selectedDegree hnorm (by
    intro i j hij
    rw [hpow, ← natAbs_degree_difference]
    exact hdiff i j hij)

/-- The upper bound applies to a cyclotomic numerical semigroup because the
roots of its Hilbert numerator lie on the unit circle. -/
theorem paper_sum_selectedDegree_sq_le (hgen : Generates M p.n) (hmarkov : p.Markov)
    (hcyclotomic : M.IsCyclotomic) :
    (∑ i : Fin 6, p.selectedDegree i ^ 2) ≤ p.resolutionTopDegree ^ 2 :=
  p.paper_sum_selectedDegree_sq_le_of_unit_roots M hgen hmarkov
    (hilbertNumerator_roots_unit M p.n p.n_pos hcyclotomic)

end CyclotomicE4.BresinskyData
