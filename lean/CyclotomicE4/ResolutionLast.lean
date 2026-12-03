import CyclotomicE4.ResolutionMaps

namespace CyclotomicE4.BresinskyData

open MvPolynomial
open scoped Polynomial

variable (p : BresinskyData) (K : Type*) [Field K]

/-- The two pairs of rows with matching zero entries give the four
two-by-two elimination identities for a vector in the kernel. -/
private theorem kernel_proportional (v : Fin 5 → ResolutionRing K)
    (hv : p.secondDifferential K v = 0) (i : Fin 5) :
    p.resolutionBinomial K 4 * v i = p.resolutionBinomial K i * v 4 := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  have h3 := congrFun hv 3
  simp [secondDifferential, resolutionMatrix, dotProduct, Fin.sum_univ_five] at h0 h1 h2 h3
  fin_cases i
  all_goals
    simp [p.resolutionBinomial_formula, Fin.prod_univ_four, leftExponents, rightExponents, pow_add]
  · linear_combination -(X 0 ^ p.a 0) * h1 + X 3 ^ p.a 3 * h3
  · linear_combination X 0 ^ p.a 0 * h0 - X 1 ^ p.a 1 * h2
  · linear_combination X 1 ^ p.a 1 * h1 - X 2 ^ p.a 2 * h3
  · linear_combination X 2 ^ p.a 2 * h2 - X 3 ^ p.a 3 * h0

/-- In the first variable, the first binomial is monic and the fourth is
a nonzero constant. Reduction modulo the first binomial preserves scalar
multiplication by that constant. -/
private theorem first_binomial_dvd (u v : ResolutionRing K)
    (h : p.resolutionBinomial K 3 * u = p.resolutionBinomial K 0 * v) :
    p.resolutionBinomial K 0 ∣ u := by
  let E := MvPolynomial.finSuccEquiv K 3
  let f := p.resolutionBinomial K 0
  let g := p.resolutionBinomial K 3
  let yCoeff := (X 0 : MvPolynomial (Fin 3) K)
  let zCoeff := (X 1 : MvPolynomial (Fin 3) K)
  let wCoeff := (X 2 : MvPolynomial (Fin 3) K)
  have hX0 : E (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hX1 : E (X 1) = Polynomial.C yCoeff := MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have hX2 : E (X 2) = Polynomial.C zCoeff := MvPolynomial.finSuccEquiv_X_succ (j := 1)
  have hX3 : E (X 3) = Polynomial.C wCoeff := MvPolynomial.finSuccEquiv_X_succ (j := 2)
  have hf : E f = Polynomial.X ^ (p.a 0 + p.b 0) -
      Polynomial.C (zCoeff ^ p.b 2 * wCoeff ^ p.a 3) := by
    simp [f, p.resolutionBinomial_formula, Fin.prod_univ_four, leftExponents, rightExponents,
      hX0, hX2, hX3, Polynomial.C_mul, Polynomial.C_pow]
  let c := wCoeff ^ (p.a 3 + p.b 3) - yCoeff ^ p.b 1 * zCoeff ^ p.a 2
  have hg : E g = Polynomial.C c := by
    simp [g, c, p.resolutionBinomial_formula, Fin.prod_univ_four, leftExponents,
      rightExponents, hX1, hX2, hX3, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow]
  have hmonic : (E f).Monic := by
    rw [hf]
    exact Polynomial.monic_X_pow_sub_C _ (Nat.add_pos_left (p.a_pos 0) _).ne'
  have hc : Polynomial.C c ≠ 0 := by
    rw [← hg]
    exact fun hz => p.resolutionBinomial_ne_zero K 3 (E.injective (hz.trans (map_zero E).symm))
  have hdvd : E f ∣ Polynomial.C c * E u := by
    refine ⟨E v, ?_⟩
    change g * u = f * v at h
    rw [← hg, ← map_mul, ← map_mul, h]
  have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).2 hdvd
  rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
    Polynomial.smul_eq_C_mul] at hmod
  obtain ⟨r, hr⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).1
    ((mul_eq_zero.mp hmod).resolve_left hc)
  refine ⟨E.symm r, E.injective ?_⟩
  simpa using hr

/-- Exactness at the left rank-five term of the displayed resolution.
The argument uses the zero pattern of the matrix and monic division. -/
theorem thirdDifferential_exact :
    Function.Exact (p.thirdDifferential K) (p.secondDifferential K) := by
  intro v
  constructor
  · intro hv
    let f := p.resolutionBinomial K
    have hrel := p.kernel_proportional K v hv
    have h03 : f 3 * v 0 = f 0 * v 3 := by
      apply mul_left_cancel₀ (p.resolutionBinomial_ne_zero K 4)
      calc
        f 4 * (f 3 * v 0) = f 3 * (f 4 * v 0) := by ring
        _ = f 3 * (f 0 * v 4) := by rw [hrel 0]
        _ = f 0 * (f 3 * v 4) := by ring
        _ = f 0 * (f 4 * v 3) := by rw [hrel 3]
        _ = f 4 * (f 0 * v 3) := by ring
    obtain ⟨r, hr⟩ := p.first_binomial_dvd K (v 0) (v 3) h03
    have h4 : v 4 = r * f 4 := by
      apply mul_left_cancel₀ (p.resolutionBinomial_ne_zero K 0)
      calc
        f 0 * v 4 = f 4 * v 0 := (hrel 0).symm
        _ = f 0 * (r * f 4) := by rw [hr]; ring
    refine ⟨r, funext fun i => ?_⟩
    change r * f i = v i
    apply mul_left_cancel₀ (p.resolutionBinomial_ne_zero K 4)
    calc
      f 4 * (r * f i) = f i * (r * f 4) := by ring
      _ = f i * v 4 := by rw [h4]
      _ = f 4 * v i := (hrel i).symm
  · rintro ⟨r, rfl⟩
    exact p.second_third_zero K r

end CyclotomicE4.BresinskyData
