import CyclotomicE4.FactorizationSupport
import CyclotomicE4.LogDefinitions

namespace CyclotomicE4

open scoped Pointwise

private theorem coeff_mul_ne_zero {A B : PowerSeries ℂ} {m : ℕ}
    (h : PowerSeries.coeff m (A * B) ≠ 0) :
    ∃ a b : ℕ, a + b = m ∧ PowerSeries.coeff a A ≠ 0 ∧ PowerSeries.coeff b B ≠ 0 := by
  classical
  by_contra! hz
  apply h
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
  by_cases hA : PowerSeries.coeff a A = 0
  · rw [hA, zero_mul]
  · rw [hz a b (Finset.mem_antidiagonal.mp hab) hA, mul_zero]

/-- Lemma 2.16. The logarithm is supported on the multiply factorizable degrees,
and agrees with its linear term outside their pairwise sums. -/
theorem formalLog_support (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (hgen : Generates M n) (m : ℕ) :
    (m ∉ multipleFactorizations n →
      PowerSeries.coeff m (formalLog (hilbertNumerator M n)) = 0) ∧
    (m ∉ multipleFactorizations n + multipleFactorizations n →
      PowerSeries.coeff m (formalLog (hilbertNumerator M n)) =
        (hilbertNumerator M n - 1).coeff m) := by
  classical
  let U := multipleFactorizations n
  let Q := hilbertNumerator M n
  let A : PowerSeries ℂ := ((Q - 1 : Polynomial ℂ) : PowerSeries ℂ)
  have hA (k : ℕ) : PowerSeries.coeff k A ≠ 0 → k ∈ U := by
    contrapose!
    simpa only [A, Polynomial.coeff_coe] using
      (coeff_hilbertNumerator_sub_one_eq_zero M n hn hgen (m := k))
  have hsum {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) : a + b ∈ U := by
    obtain ⟨v, hv, _, _, _⟩ := hb
    exact multipleFactorizations_add_of_fiber_nonempty n ha ⟨v, hv⟩
  have hpow (d k : ℕ) (hd : 0 < d) (hk : PowerSeries.coeff k (A ^ d) ≠ 0) : k ∈ U := by
    induction d generalizing k with
    | zero => omega
    | succ d ih =>
      by_cases hz : d = 0
      · subst d
        apply hA k
        simpa using hk
      · rw [pow_succ] at hk
        obtain ⟨a, b, rfl, ha, hb⟩ := coeff_mul_ne_zero hk
        exact hsum (ih a (Nat.pos_of_ne_zero hz) ha) (hA b hb)
  have hpow2 (d k : ℕ) (hd : 1 < d) (hk : PowerSeries.coeff k (A ^ d) ≠ 0) :
      k ∈ U + U := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [pow_succ] at hk
    obtain ⟨a, b, rfl, ha, hb⟩ := coeff_mul_ne_zero hk
    exact Set.add_mem_add (hpow d a (by omega) ha) (hA b hb)
  have hcoeff : PowerSeries.coeff m (formalLog Q) =
      finsum (fun d : ℕ => (if d = 0 then 0 else (-1 : ℂ) ^ (d + 1) / d) *
        PowerSeries.coeff m (A ^ d)) := by
    exact formalLog_coeff_expansion Q (hilbertNumerator_coeff_zero M n hn) m
  rw [hcoeff]
  constructor
  · intro hm
    apply finsum_eq_zero_of_forall_eq_zero
    intro d
    by_cases hd : d = 0
    · subst d; simp
    · rw [show PowerSeries.coeff m (A ^ d) = 0 from
        not_ne_iff.mp (fun h => hm (hpow d m (Nat.pos_of_ne_zero hd) h)), mul_zero]
  · intro hm
    rw [finsum_eq_single _ 1]
    · simp [A, Q, Polynomial.coeff_one]
    · intro d hd
      by_cases hz : d = 0
      · subst d; simp
      · rw [show PowerSeries.coeff m (A ^ d) = 0 from
          not_ne_iff.mp (fun h => hm (hpow2 d m (by omega) h)), mul_zero]

end CyclotomicE4
