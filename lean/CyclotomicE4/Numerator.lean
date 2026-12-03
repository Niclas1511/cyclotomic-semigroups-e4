import CyclotomicE4.PaperSetup
import Mathlib.RingTheory.PowerSeries.Basic

/-! Hilbert numerators, their degrees, and the squarefree divisor complexes. -/
namespace CyclotomicE4

open Polynomial

noncomputable section

/-- The conductor is one past the last gap, or zero for (mathbb N). -/
def conductor (M : NumericalSemigroup) : ℕ :=
  M.finite_gaps.toFinset.sup (fun g => g + 1)

/-- Every gap lies strictly below the conductor. -/
theorem gap_lt_conductor (M : NumericalSemigroup) {m : ℕ}
    (hm : m ∉ M.toAddSubmonoid) : m < conductor M := by
  exact Nat.lt_of_succ_le (Finset.le_sup (f := fun g => g + 1)
    (M.finite_gaps.mem_toFinset.mpr hm))

/-- Every natural number at or above the conductor is in the semigroup. -/
theorem mem_of_conductor_le (M : NumericalSemigroup) {m : ℕ}
    (hm : conductor M ≤ m) : m ∈ M.toAddSubmonoid := by
  by_contra hgap
  exact (gap_lt_conductor M hgap).not_ge hm

/-- When the conductor is positive, its predecessor is the largest gap. -/
theorem conductor_sub_one_not_mem (M : NumericalSemigroup) (hc : 0 < conductor M) :
    conductor M - 1 ∉ M.toAddSubmonoid := by
  classical
  have hs : M.finite_gaps.toFinset.Nonempty := by
    by_contra h
    exact hc.ne' (by simp [conductor, Finset.not_nonempty_iff_eq_empty.mp h])
  obtain ⟨g, hg, he⟩ := Finset.exists_mem_eq_sup _ hs (fun k => k + 1)
  change conductor M = g + 1 at he
  rw [he, Nat.add_sub_cancel]
  exact M.finite_gaps.mem_toFinset.mp hg

/-- Use integers so that the Frobenius number of (mathbb N) is (-1). -/
def frobeniusNumber (M : NumericalSemigroup) : ℤ := (conductor M : ℤ) - 1

/-- A numbering of the four minimal generators. -/
def NumberedGenerators (M : NumericalSemigroup) (n : Fin 4 → ℕ) : Prop :=
  ∃ e : Fin 4 ≃ M.MinimalGenerator, ∀ i, n i = (e i).val.val

/-- The given four weights generate (M). -/
def Generates (M : NumericalSemigroup) (n : Fin 4 → ℕ) : Prop :=
  ∀ m : ℕ, m ∈ M.toAddSubmonoid ↔ (fiber n m).Nonempty

/-- The geometric factor ((1-X^n)/(1-X)), including the empty sum for (n=0). -/
def geometric (n : ℕ) : Polynomial ℂ := ∑ j ∈ Finset.range n, X ^ j

private theorem one_sub_X_mul_geometric (n : ℕ) :
    (1 - (X : Polynomial ℂ)) * geometric n = 1 - X ^ n := by
  have h := geom_sum_mul (X : Polynomial ℂ) n
  dsimp [geometric]
  linear_combination -h

private theorem one_sub_X_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    (1 - (X : Polynomial R)) ≠ 0 := by
  rw [← neg_sub, neg_ne_zero, ← C_1]
  exact X_sub_C_ne_zero _

/-- (Q_M=P_M(1-X^{n_1})cdots(1-X^{n_4})/(1-X)), with the
division performed by writing the first factor as a geometric sum. -/
def hilbertNumerator (M : NumericalSemigroup) (n : Fin 4 → ℕ) : Polynomial ℂ :=
  (M.semigroupPolynomial.map (Int.castRingHom ℂ) * geometric (n 0)) *
    ∏ i : Fin 3, (1 - X ^ n i.succ)

/-- Equation (2.2), in polynomials before passing to formal power series. -/
theorem one_sub_X_mul_hilbertNumerator (M : NumericalSemigroup) (n : Fin 4 → ℕ) :
    (1 - X) * hilbertNumerator M n =
      M.semigroupPolynomial.map (Int.castRingHom ℂ) * ∏ i : Fin 4, (1 - X ^ n i) := by
  have hprod := Fin.prod_univ_succ (fun i : Fin 4 => (1 : Polynomial ℂ) - X ^ n i)
  rw [hilbertNumerator, hprod, ← one_sub_X_mul_geometric]
  ring

/-- Each factor on the right of (2.2) contributes a factor `1 - X`.
Canceling the one on the left leaves three such factors in `Q_M`. -/
theorem one_sub_X_pow_three_dvd_hilbertNumerator (M : NumericalSemigroup) (n : Fin 4 → ℕ) :
    (1 - X) ^ 3 ∣ hilbertNumerator M n := by
  have hprod : (1 - X : Polynomial ℂ) ^ 4 ∣ ∏ i : Fin 4, (1 - X ^ n i) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ : Fin 4 => (1 - X : Polynomial ℂ))
        (fun i => 1 - X ^ n i) (fun i _ => ⟨geometric (n i), (one_sub_X_mul_geometric (n i)).symm⟩)
  have hDvd : (1 - X : Polynomial ℂ) ^ 4 ∣ (1 - X) * hilbertNumerator M n := by
    rw [one_sub_X_mul_hilbertNumerator]
    exact hprod.trans (dvd_mul_left _ _)
  rw [show (1 - X : Polynomial ℂ) ^ 4 = (1 - X) * (1 - X) ^ 3 from pow_succ' _ 3] at hDvd
  exact (mul_dvd_mul_iff_left one_sub_X_ne_zero).mp hDvd

/-- The Hilbert series with coefficient one on the semigroup and zero elsewhere. -/
def hilbertSeries (M : NumericalSemigroup) : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk (fun m => if m ∈ M.toAddSubmonoid then 1 else 0)

/-- The alternating sum of shifts in the resolution of Theorem 2.7. -/
def resolutionNumerator (p : BresinskyData) (D : ℕ) : Polynomial ℂ :=
  1 - ∑ i, X ^ p.degree i + ∑ i, X ^ (D - p.degree i) - X ^ D

private theorem coeff_sum_monomial_indicator {R : Type*} [Semiring R] (s : Finset ℕ) (m : ℕ) :
    (∑ j ∈ s, (X : Polynomial R) ^ j).coeff m = if m ∈ s then 1 else 0 := by
  simp [finsetSum_coeff, coeff_X_pow]

/-- The gap sum has degree equal to the largest gap when there is a gap. -/
theorem gap_sum_natDegree (M : NumericalSemigroup) (hc : 0 < conductor M) :
    (∑ j ∈ M.finite_gaps.toFinset, (X : Polynomial ℤ) ^ j).natDegree = conductor M - 1 := by
  have hmax (j : ℕ) (hj : j ∈ M.finite_gaps.toFinset) : j ≤ conductor M - 1 := by
    have h := gap_lt_conductor M (M.finite_gaps.mem_toFinset.mp hj)
    omega
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [coeff_sum_monomial_indicator, if_neg (fun h => (hmax m h).not_gt hm)]
  · apply le_natDegree_of_ne_zero
    rw [coeff_sum_monomial_indicator, if_pos (M.finite_gaps.mem_toFinset.mpr
      (conductor_sub_one_not_mem M hc))]
    exact one_ne_zero

private theorem natDegree_one_sub_X_pow {R : Type*} [Ring R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) : (1 - (X : Polynomial R) ^ n).natDegree = n := by
  rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp [hn]

theorem semigroupPolynomial_coeff_zero (M : NumericalSemigroup) :
    M.semigroupPolynomial.coeff 0 = 1 := by
  classical
  have hg : 0 ∉ M.finite_gaps.toFinset := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using M.toAddSubmonoid.zero_mem
  simp [NumericalSemigroup.semigroupPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow, hg]

/-- The numerator has constant term one. -/
theorem hilbertNumerator_coeff_zero (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) : (hilbertNumerator M n).coeff 0 = 1 := by
  simp [hilbertNumerator, Fin.prod_univ_three, geometric, semigroupPolynomial_coeff_zero,
    coeff_X_pow, hn 0, (hn 1).ne, (hn 2).ne, (hn 3).ne]

/-- The semigroup polynomial has degree equal to the conductor. -/
theorem semigroupPolynomial_natDegree (M : NumericalSemigroup) :
    M.semigroupPolynomial.natDegree = conductor M := by
  classical
  by_cases h : M.finite_gaps.toFinset.Nonempty
  · obtain ⟨g, hg⟩ := h
    have hc := Nat.zero_lt_of_lt (gap_lt_conductor M (M.finite_gaps.mem_toFinset.mp hg))
    let G : Polynomial ℤ := ∑ j ∈ M.finite_gaps.toFinset, X ^ j
    have hG : G ≠ 0 := by
      intro hzero
      have hcoeff : G.coeff g = 1 := by
        simp only [G, coeff_sum_monomial_indicator, if_pos hg]
      simp [hzero] at hcoeff
    have hprod : ((1 - X) * G).natDegree = conductor M := by
      have hX : (1 - (X : Polynomial ℤ)).natDegree = 1 := by
        simpa using (natDegree_one_sub_X_pow (R := ℤ) (n := 1) Nat.one_pos)
      rw [natDegree_mul one_sub_X_ne_zero hG, hX, gap_sum_natDegree M hc]
      omega
    change (1 - (1 - X) * G).natDegree = conductor M
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simpa [hprod] using hc), hprod]
  · simp [NumericalSemigroup.semigroupPolynomial, conductor, Finset.not_nonempty_iff_eq_empty.mp h]

private theorem semigroupPolynomial_complex_natDegree (M : NumericalSemigroup) :
    (M.semigroupPolynomial.map (Int.castRingHom ℂ)).natDegree = conductor M := by
  rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective),
    semigroupPolynomial_natDegree]

/-- The second equality of Lemma 2.8, obtained by comparing degrees in (2.2). -/
theorem hilbertNumerator_degree (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) :
    ((hilbertNumerator M n).natDegree : ℤ) = frobeniusNumber M + ∑ i, (n i : ℤ) := by
  have hP0 : (M.semigroupPolynomial.map (Int.castRingHom ℂ)).coeff 0 = 1 := by
    simp [semigroupPolynomial_coeff_zero]
  have hP : M.semigroupPolynomial.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h; simp [h] at hP0
  have hQ : hilbertNumerator M n ≠ 0 := by
    intro h
    have hQ0 := hilbertNumerator_coeff_zero M n hn
    simp [h] at hQ0
  have hX (i : Fin 4) : 1 - (X : Polynomial ℂ) ^ n i ≠ 0 := by
    intro h
    have h0 := natDegree_one_sub_X_pow (R := ℂ) (hn i)
    rw [h, natDegree_zero] at h0
    exact (hn i).ne' h0.symm
  have hprod : (∏ i : Fin 4, (1 - (X : Polynomial ℂ) ^ n i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hX i
  have hone : (1 - (X : Polynomial ℂ)).natDegree = 1 := by
    simpa using (natDegree_one_sub_X_pow (R := ℂ) (n := 1) Nat.one_pos)
  have hdegree := congrArg Polynomial.natDegree (one_sub_X_mul_hilbertNumerator M n)
  rw [natDegree_mul one_sub_X_ne_zero hQ, hone, natDegree_mul hP hprod,
    semigroupPolynomial_complex_natDegree,
    natDegree_prod _ _ (fun i _ => hX i)] at hdegree
  simp_rw [natDegree_one_sub_X_pow (hn _)] at hdegree
  have hdegreeZ := congrArg (Nat.cast : ℕ → ℤ) hdegree
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hdegreeZ
  unfold frobeniusNumber
  omega

/-- Lemma 2.8: the top resolution shift is the numerator degree. -/
theorem resolutionTopDegree_eq (M : NumericalSemigroup) (p : BresinskyData) (D : ℕ)
    (hshift : ∀ i, 0 < p.degree i ∧ p.degree i < D)
    (hQ : hilbertNumerator M p.n = resolutionNumerator p D) :
    D = (hilbertNumerator M p.n).natDegree ∧
      (D : ℤ) = frobeniusNumber M + ∑ i, (p.n i : ℤ) := by
  have coeff_sum_zero (m : ℕ) (h : D ≤ m) :
      (∑ i : Fin 5, (X : Polynomial ℂ) ^ p.degree i).coeff m = 0 := by
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by
      simp [coeff_X_pow, ne_of_gt (lt_of_lt_of_le (hshift i).2 h)]
  have coeff_dual_zero (m : ℕ) (h : D ≤ m) :
      (∑ i : Fin 5, (X : Polynomial ℂ) ^ (D - p.degree i)).coeff m = 0 := by
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by
      have hi : D - p.degree i < m := by have := hshift i; omega
      simp [coeff_X_pow, ne_of_gt hi]
  have hD : 0 < D := lt_trans (hshift 0).1 (hshift 0).2
  have htop : (resolutionNumerator p D).coeff D = -1 := by
    simp [resolutionNumerator, coeff_sum_zero D le_rfl, coeff_dual_zero D le_rfl,
      coeff_one, hD.ne']
  have hdegree : D = (hilbertNumerator M p.n).natDegree := by
    rw [hQ]
    apply le_antisymm
    · exact le_natDegree_of_ne_zero (by rw [htop]; norm_num)
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      simp [resolutionNumerator, coeff_sum_zero m hm.le, coeff_dual_zero m hm.le,
        coeff_one, (lt_trans hD hm).ne', hm.ne']
  exact ⟨hdegree, hdegree ▸ hilbertNumerator_degree M p.n p.n_pos⟩

/-- Lemma 2.10: the first five shifts sum to twice the top shift. -/
theorem twice_topDegree (M : NumericalSemigroup) (p : BresinskyData) (D : ℕ)
    (hshift : ∀ i, p.degree i ≤ D)
    (hQ : hilbertNumerator M p.n = resolutionNumerator p D) :
    2 * D = ∑ i, p.degree i := by
  have hz : (hilbertNumerator M p.n).derivative.eval 1 = 0 := by
    obtain ⟨g, hg⟩ := pow_sub_one_dvd_derivative_of_pow_dvd
      (one_sub_X_pow_three_dvd_hilbertNumerator M p.n)
    rw [hg]
    simp
  rw [hQ] at hz
  simp only [resolutionNumerator, derivative_add, derivative_sub, derivative_one,
    derivative_sum, derivative_X_pow, eval_sub, eval_add, eval_finsetSum, eval_neg, eval_C,
    eval_mul, eval_pow, eval_X, one_pow, mul_one, zero_sub,
    Nat.cast_sub (hshift _)] at hz
  have hsum : ∑ i : Fin 5, ((D : ℂ) - (p.degree i : ℂ)) =
      (5 : ℂ) * D - ∑ i, (p.degree i : ℂ) := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [hsum] at hz
  have hcast : (2 : ℂ) * D = ∑ i : Fin 5, (p.degree i : ℂ) := by
    linear_combination hz / 2
  exact_mod_cast hcast

/-- Lemma 2.11: the cycle degree relates the first four and the fifth shifts. -/
theorem cycleDegree_sum (p : BresinskyData) :
    (∑ i : Fin 4, p.degree i.castSucc) = p.degree 4 + 2 * p.cycleDegree := by
  have hmonomial : (∑ i : Fin 4, p.left i.castSucc) =
      p.right 4 + p.cycleMonomial 0 + p.cycleMonomial 2 := by
    funext j
    rw [Fin.sum_univ_four]
    fin_cases j <;>
      simp [leftExponents, rightExponents, BresinskyData.cycleMonomial, Fin.castSucc, add_comm]
  have hthird : weightedDegree p.n (p.cycleMonomial 2) = p.cycleDegree := by
    have h1 := p.homogeneous 1
    have h2 := p.homogeneous 2
    simp [BresinskyData.cycleDegree, BresinskyData.cycleMonomial, weightedDegree, leftExponents,
      rightExponents, Fin.sum_univ_four, add_mul] at h1 h2 ⊢
    omega
  calc
    (∑ i : Fin 4, p.degree i.castSucc) = weightedDegree p.n (∑ i : Fin 4, p.left i.castSucc) := by
      simp only [Fin.sum_univ_four, weightedDegree_add, BresinskyData.degree]
    _ = weightedDegree p.n (p.right 4 + p.cycleMonomial 0 + p.cycleMonomial 2) :=
      congrArg (weightedDegree p.n) hmonomial
    _ = p.degree 4 + 2 * p.cycleDegree := by
      rw [weightedDegree_add, weightedDegree_add, ← p.homogeneous 4, hthird, two_mul]
      exact Nat.add_assoc _ _ _

/-- The second equality of Lemma 2.11. -/
theorem topDegree_eq_fifth_add_cycle (p : BresinskyData) (D : ℕ)
    (hsum : 2 * D = ∑ i, p.degree i) : D = p.degree 4 + p.cycleDegree := by
  rw [Fin.sum_univ_castSucc] at hsum
  change 2 * D = (∑ i : Fin 4, p.degree i.castSucc) + p.degree 4 at hsum
  have hc := cycleDegree_sum p
  omega

/-- Lemma 2.12: the six squared shifts exceed the square of the top shift. -/
theorem topDegree_sq_lt_sum (p : BresinskyData) (D : ℕ)
    (hsum : 2 * D = ∑ i, p.degree i) (hcycle : p.degree 0 < p.cycleDegree) :
    D ^ 2 < (∑ i, (p.degree i) ^ 2) + p.cycleDegree ^ 2 := by
  have h1 := topDegree_eq_fifth_add_cycle p D hsum
  have h2 := cycleDegree_sum p
  rw [Fin.sum_univ_castSucc]
  rw [Fin.sum_univ_four] at h2 ⊢
  change p.degree 0 + p.degree 1 + p.degree 2 + p.degree 3 =
    p.degree 4 + 2 * p.cycleDegree at h2
  change D ^ 2 < p.degree 0 ^ 2 + p.degree 1 ^ 2 + p.degree 2 ^ 2 + p.degree 3 ^ 2 +
    p.degree 4 ^ 2 + p.cycleDegree ^ 2
  let c : ℤ := p.cycleDegree
  let d : Fin 5 → ℤ := fun i => p.degree i
  have hz1 : (D : ℤ) = d 4 + c := by dsimp [d, c]; exact_mod_cast h1
  have hz2 : d 0 + d 1 + d 2 + d 3 = d 4 + 2 * c := by dsimp [d, c]; exact_mod_cast h2
  have hz3 : d 0 < c := by dsimp [d, c]; exact_mod_cast hcycle
  have hident : (D : ℤ) ^ 2 + (d 0 - c) ^ 2 + (d 1 - c) ^ 2 + (d 2 - c) ^ 2 +
      (d 3 - c) ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + c ^ 2 := by
    rw [hz1]
    linear_combination -2 * c * hz2
  have hz : (D : ℤ) ^ 2 < d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 + c ^ 2 := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hz3.ne),
      sq_nonneg (d 1 - c), sq_nonneg (d 2 - c), sq_nonneg (d 3 - c)]
  dsimp [d, c] at hz
  exact_mod_cast hz

/-- Definition 2.13. The inequality prevents truncated subtraction from
creating faces of weight greater than (m). -/
def squarefreeFaces (M : NumericalSemigroup) (n : Fin 4 → ℕ) (m : ℕ) :
    Finset (Finset (Fin 4)) := by
  classical
  exact Finset.univ.filter (fun F =>
    (∑ i ∈ F, n i) ≤ m ∧ m - (∑ i ∈ F, n i) ∈ M.toAddSubmonoid)

private def faceExponents (F : Finset (Fin 4)) (i : Fin 4) : ℕ :=
  if i ∈ F then 1 else 0

private theorem weightedDegree_faceExponents (n : Fin 4 → ℕ) (F : Finset (Fin 4)) :
    weightedDegree n (faceExponents F) = ∑ i ∈ F, n i := by
  simp [weightedDegree, faceExponents, ite_mul]

/-- A face occurs exactly when some factorization uses all variables in the face. -/
theorem mem_squarefreeFaces_iff (M : NumericalSemigroup) (n : Fin 4 → ℕ) (hgen : Generates M n)
    {F : Finset (Fin 4)} {m : ℕ} :
    F ∈ squarefreeFaces M n m ↔ ∃ u ∈ fiber n m, ∀ i ∈ F, 0 < u i := by
  classical
  simp only [squarefreeFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, hM⟩
    obtain ⟨v, hv⟩ := (hgen _).mp hM
    change weightedDegree n v = _ at hv
    refine ⟨v + faceExponents F, ?_, ?_⟩
    · change weightedDegree n (v + faceExponents F) = m
      rw [weightedDegree_add, hv, weightedDegree_faceExponents, Nat.sub_add_cancel hle]
    · intro i hi
      simp [faceExponents, hi]
  · rintro ⟨u, hu, hF⟩
    let v := fun i => u i - faceExponents F i
    have huv : v + faceExponents F = u := by
      funext i
      by_cases hi : i ∈ F
      · simp [v, faceExponents, hi, Nat.sub_add_cancel (hF i hi)]
      · simp [v, faceExponents, hi]
    change weightedDegree n u = m at hu
    rw [← huv, weightedDegree_add, weightedDegree_faceExponents] at hu
    refine ⟨by omega, (hgen _).mpr ⟨v, ?_⟩⟩
    change weightedDegree n v = m - ∑ i ∈ F, n i
    omega

/-- Multiplying the Hilbert series by the four geometric denominators gives the numerator. -/
theorem hilbertNumerator_eq_series_mul (M : NumericalSemigroup) (n : Fin 4 → ℕ) :
    (hilbertNumerator M n : PowerSeries ℂ) =
      hilbertSeries M * ∏ i : Fin 4, (1 - PowerSeries.X ^ n i) := by
  classical
  let T : PowerSeries ℂ := PowerSeries.mk (fun _ => 1)
  let G : Polynomial ℂ := ∑ j ∈ M.finite_gaps.toFinset, X ^ j
  have HT : hilbertSeries M = T - (G : PowerSeries ℂ) := by
    ext m
    simp only [hilbertSeries, T, map_sub, PowerSeries.coeff_mk, Polynomial.coeff_coe, G,
      coeff_sum_monomial_indicator, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_cases hm : m ∈ M.toAddSubmonoid <;> simp [hm]
  have hT : (1 - PowerSeries.X) * T = 1 := by
    ext m
    cases m with
    | zero => simp [sub_mul, T]
    | succ m =>
      simp [sub_mul, T, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
  have hP : (M.semigroupPolynomial.map (Int.castRingHom ℂ) : PowerSeries ℂ) =
      hilbertSeries M * (1 - PowerSeries.X) := by
    rw [mul_comm, HT, mul_sub, hT]
    simp only [NumericalSemigroup.semigroupPolynomial, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_X, G]
  have hg' : (1 - PowerSeries.X) * (geometric (n 0) : PowerSeries ℂ) =
      1 - PowerSeries.X ^ n 0 := by
    simpa using congrArg (fun f : Polynomial ℂ => (f : PowerSeries ℂ))
      (one_sub_X_mul_geometric (n 0))
  have hproduct :
      ((↑(∏ i : Fin 3, (1 - (X : Polynomial ℂ) ^ n i.succ) : Polynomial ℂ)) : PowerSeries ℂ) =
        ∏ i : Fin 3, (1 - PowerSeries.X ^ n i.succ) := by
    simp [Fin.prod_univ_three]
  have hfirst : (hilbertSeries M * (1 - PowerSeries.X)) * (geometric (n 0) : PowerSeries ℂ) =
      hilbertSeries M * (1 - PowerSeries.X ^ n 0) := by
    rw [mul_assoc, hg']
  rw [hilbertNumerator, Polynomial.coe_mul, Polynomial.coe_mul, hproduct, hP, hfirst, mul_assoc]
  exact congrArg (hilbertSeries M * ·)
    (Fin.prod_univ_succ (fun i : Fin 4 => (1 : PowerSeries ℂ) - PowerSeries.X ^ n i)).symm

/-- Proposition 2.14: a numerator coefficient is the alternating face sum. -/
theorem coeff_hilbertNumerator_eq_faceSum (M : NumericalSemigroup) (n : Fin 4 → ℕ)
    (_ : 0 < n 0) (m : ℕ) :
    (hilbertNumerator M n).coeff m =
      ∑ F ∈ squarefreeFaces M n m, (-1 : ℂ) ^ F.card := by
  classical
  rw [← Polynomial.coeff_coe, hilbertNumerator_eq_series_mul,
    Finset.prod_sub (fun _ : Fin 4 => 1) (fun i => PowerSeries.X ^ n i), Finset.mul_sum, map_sum]
  rw [show (Finset.univ : Finset (Fin 4)).powerset = (Finset.univ : Finset (Finset (Fin 4))) by
    ext F; simp]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  unfold squarefreeFaces
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  let k : ℕ := ∑ i ∈ F, n i
  change PowerSeries.coeff m (hilbertSeries M * ((-1) ^ F.card * PowerSeries.X ^ k)) =
    if k ≤ m ∧ m - k ∈ M.toAddSubmonoid then (-1 : ℂ) ^ F.card else 0
  rw [show hilbertSeries M * ((-1) ^ F.card * PowerSeries.X ^ k) =
      (PowerSeries.C ((-1 : ℂ) ^ F.card)) * (hilbertSeries M * PowerSeries.X ^ k) by
    simp only [map_pow, map_neg, map_one]
    ring, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  by_cases hk : k ≤ m <;> simp [hk, hilbertSeries]

/-- The set (U_M) of degrees with at least two factorizations. -/
def multipleFactorizations (n : Fin 4 → ℕ) : Set ℕ :=
  {m | ∃ u ∈ fiber n m, ∃ v ∈ fiber n m, u ≠ v}

/-- Lemma 2.15: (Q_M-1) is supported on the degrees with multiple factorizations. -/
theorem coeff_hilbertNumerator_sub_one_eq_zero (M : NumericalSemigroup)
    (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i) (hgen : Generates M n)
    {m : ℕ} (hm : m ∉ multipleFactorizations n) :
    (hilbertNumerator M n - 1).coeff m = 0 := by
  classical
  by_cases hm0 : m = 0
  · subst m
    simp [hilbertNumerator_coeff_zero M n hn]
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg hm0, sub_zero,
    coeff_hilbertNumerator_eq_faceSum M n (hn 0)]
  by_cases he : (fiber n m).Nonempty
  · obtain ⟨u, hu⟩ := he
    have unique (v : Fin 4 → ℕ) (hv : v ∈ fiber n m) : v = u := by
      by_contra hne
      exact hm ⟨v, hv, u, hu, hne⟩
    let s := Finset.univ.filter (fun i : Fin 4 => 0 < u i)
    have hs : s.Nonempty := by
      by_contra hz
      have hzero (i : Fin 4) : u i = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        exact hz ⟨i, by simp [s, h]⟩
      change weightedDegree n u = m at hu
      simp [weightedDegree, hzero] at hu
      exact hm0 hu.symm
    have hfaces : squarefreeFaces M n m = s.powerset := by
      ext F
      rw [mem_squarefreeFaces_iff M n hgen, Finset.mem_powerset]
      constructor
      · rintro ⟨v, hv, hF⟩ i hi
        simp [s, ← unique v hv, hF i hi]
      · intro hF
        exact ⟨u, hu, fun i hi => (Finset.mem_filter.mp (hF hi)).2⟩
    rw [hfaces]
    have hsign := Finset.prod_sub (fun _ : Fin 4 => (1 : ℂ)) (fun _ => 1) s
    simpa [hs.ne_empty, Finset.prod_const] using hsign.symm
  · have hfaces : squarefreeFaces M n m = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF => ?_
      obtain ⟨u, hu, _⟩ := (mem_squarefreeFaces_iff M n hgen).mp hF
      exact he ⟨u, hu⟩
    simp [hfaces]

end
end CyclotomicE4
