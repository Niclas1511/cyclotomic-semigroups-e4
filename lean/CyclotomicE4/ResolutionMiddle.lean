import CyclotomicE4.ResolutionLast
import CyclotomicE4.ResolutionRegular

namespace CyclotomicE4.BresinskyData

open MvPolynomial Matrix

private def pfaffianFour {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) : R :=
  B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2

private def pfaffianCompanion {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![0, -B 2 3, B 1 3, -B 1 2;
     B 2 3, 0, -B 0 3, B 0 2;
     -B 1 3, B 0 3, 0, -B 0 1;
     B 1 2, -B 0 2, B 0 1, 0]

private theorem pfaffianCompanion_spec {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i, B i i = 0) (hskew : ∀ i j, B j i = -B i j)
    (v : Fin 4 → R) (i : Fin 4) :
    B.mulVec ((pfaffianCompanion B).mulVec v) i = pfaffianFour B * v i := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, pfaffianCompanion, pfaffianFour, Fin.sum_univ_four,
      hdiag, hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3] <;> ring

variable (p : BresinskyData) (K : Type*) [Field K]

private theorem resolutionMatrix_diag (i : Fin 5) : p.resolutionMatrix K i i = 0 := by
  fin_cases i <;> simp [resolutionMatrix]

private theorem resolutionMatrix_skew (i j : Fin 5) :
    p.resolutionMatrix K j i = -(p.resolutionMatrix K i j) := by
  fin_cases i <;> fin_cases j <;> simp [resolutionMatrix]

private def omittedIndex : Fin 5 → Fin 4 → Fin 5 :=
  ![![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 4], ![0, 1, 2, 3]]

private theorem omittedIndex_eq (i : Fin 5) (j : Fin 4) :
    i.succAbove j = omittedIndex i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem principal_pfaffian (i : Fin 5) :
    pfaffianFour ((p.resolutionMatrix K).submatrix i.succAbove i.succAbove) =
      (-1 : ResolutionRing K) ^ (i : ℕ) * p.resolutionBinomial K i := by
  fin_cases i <;>
    simp [pfaffianFour, Matrix.submatrix_apply, omittedIndex_eq, omittedIndex, resolutionMatrix,
      p.resolutionBinomial_formula, Fin.prod_univ_four, leftExponents, rightExponents, pow_add] <;> ring

/-- Each Pfaffian annihilates the homology of the middle rank-five term.
The companion solves the four retained rows of a principal submatrix.
The syzygy identity determines the omitted row. -/
private theorem binomial_smul_mem_range (v : Fin 5 → ResolutionRing K)
    (hv : p.firstDifferential K v = 0) (i : Fin 5) :
    p.resolutionBinomial K i • v ∈ (p.secondDifferential K).range := by
  let B := (p.resolutionMatrix K).submatrix i.succAbove i.succAbove
  let w' := (pfaffianCompanion B).mulVec (fun j => v (i.succAbove j))
  let w := Fin.insertNth (α := fun _ => ResolutionRing K) i 0 w'
  let t := pfaffianFour B • v
  let q := p.secondDifferential K w
  have hOther (j : Fin 4) : q (i.succAbove j) = t (i.succAbove j) := by
    have hcompanion := pfaffianCompanion_spec B
      (fun j => p.resolutionMatrix_diag K (i.succAbove j))
      (fun j k => p.resolutionMatrix_skew K (i.succAbove j) (i.succAbove k))
      (fun j => v (i.succAbove j)) j
    change ((p.resolutionMatrix K).mulVec w) (i.succAbove j) =
      pfaffianFour B * v (i.succAbove j)
    simp only [Matrix.mulVec, dotProduct] at hcompanion ⊢
    rw [Fin.sum_univ_succAbove _ i]
    simpa [w, B, w', Fin.insertNth_apply_succAbove, Matrix.mulVec, dotProduct] using hcompanion
  have hOmitted : q i = t i := by
    have hq : p.firstDifferential K q = 0 := p.first_second_zero K w
    have ht : p.firstDifferential K t = 0 := by simp [t, hv]
    change ∑ j, q j * p.resolutionBinomial K j = 0 at hq
    change ∑ j, t j * p.resolutionBinomial K j = 0 at ht
    rw [Fin.sum_univ_succAbove _ i] at hq ht
    simp only [hOther] at hq
    exact mul_right_cancel₀ (p.resolutionBinomial_ne_zero K i) (add_right_cancel (hq.trans ht.symm))
  have hq : q = t := by
    funext j
    exact i.succAboveCases (α := fun j => q j = t j) hOmitted hOther j
  let s : ResolutionRing K := (-1) ^ (i : ℕ)
  have hs : s * s = 1 := by
    fin_cases i <;> simp [s] <;> ring
  refine ⟨s • w, ?_⟩
  rw [map_smul, ← show q = p.secondDifferential K w from rfl, hq]
  change s • (pfaffianFour B • v) = _
  rw [show pfaffianFour B = s * p.resolutionBinomial K i from p.principal_pfaffian K i,
    ← mul_smul, ← mul_assoc, hs, one_mul]

private theorem smul_mem_range_of_first_range (v : Fin 5 → ResolutionRing K)
    (hv : p.firstDifferential K v = 0) {r : ResolutionRing K}
    (hr : r ∈ (p.firstDifferential K).range) :
    r • v ∈ (p.secondDifferential K).range := by
  obtain ⟨c, rfl⟩ := hr
  choose w hw using p.binomial_smul_mem_range K v hv
  refine ⟨∑ i, c i • w i, ?_⟩
  change _ = (∑ i, c i * p.resolutionBinomial K i) • v
  simp only [map_sum, map_smul, hw, Finset.sum_smul, mul_smul]

private theorem regularRelation_mem_range (hm : p.Markov) (i : Fin 4) :
    resolutionRegularRelation K p.n i ∈ (p.firstDifferential K).range := by
  apply ((p.firstDifferential_exact K hm) _).1
  apply (Submodule.Quotient.mk_eq_zero _).2
  change p.resolutionPresentation K (resolutionRegularRelation K p.n i) = 0
  simp only [resolutionRegularRelation, map_sub, map_pow, resolutionPresentation,
    MvPolynomial.aeval_X, sub_eq_zero, ← pow_mul]
  rw [Nat.mul_comm (p.n i)]

/-- Exactness at the right rank-five term of the displayed resolution.
Three monic relations annihilate homology. The relations among their lifts
allow a successive cancellation modulo the first two relations. -/
theorem secondDifferential_exact (hm : p.Markov) :
    Function.Exact (p.secondDifferential K) (p.firstDifferential K) := by
  intro v
  constructor
  · intro hv
    let t := resolutionRegularRelation K p.n
    have hlift (i : Fin 4) :
        t i • v ∈ (p.secondDifferential K).range :=
      p.smul_mem_range_of_first_range K v hv (p.regularRelation_mem_range K hm i)
    obtain ⟨a, ha⟩ := hlift 0
    obtain ⟨b, hb⟩ := hlift 1
    obtain ⟨c, hc⟩ := hlift 2
    have hpair (x y : ResolutionRing K) (u w : Fin 5 → ResolutionRing K)
        (hu : p.secondDifferential K u = x • v) (hw : p.secondDifferential K w = y • v) :
        ∃ r, p.thirdDifferential K r = y • u - x • w := by
      apply ((p.thirdDifferential_exact K) _).1
      simp only [map_sub, map_smul, hu, hw, ← mul_smul, mul_comm y x, sub_self]
    obtain ⟨r01, hr01⟩ := hpair (t 0) (t 1) a b ha hb
    obtain ⟨r02, hr02⟩ := hpair (t 0) (t 2) a c ha hc
    obtain ⟨r12, hr12⟩ := hpair (t 1) (t 2) b c hb hc
    have hcombination : t 2 * r01 - t 1 * r02 + t 0 * r12 = 0 := by
      apply p.thirdDifferential_injective K
      change p.thirdDifferential K (t 2 • r01 - t 1 • r02 + t 0 • r12) = _
      simp only [map_add, map_sub, map_smul, map_zero, hr01, hr02, hr12]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    have hmem : t 2 * r01 ∈ Ideal.span ({t 0, t 1} : Set (ResolutionRing K)) := by
      apply Ideal.mem_span_pair.mpr
      exact ⟨-r12, r02, by linear_combination -hcombination⟩
    obtain ⟨u, w, hr⟩ := Ideal.mem_span_pair.mp
      (relation_three_mul_mem_span_two K p.n (p.n_pos 3) hmem)
    let a' := a - p.thirdDifferential K w
    let b' := b + p.thirdDifferential K u
    have hrelation (i : Fin 5) : t 1 * a' i = t 0 * b' i := by
      have hi := congrFun hr01 i
      change r01 * p.resolutionBinomial K i = t 1 * a i - t 0 * b i at hi
      change t 1 * (a i - w * p.resolutionBinomial K i) =
        t 0 * (b i + u * p.resolutionBinomial K i)
      linear_combination -hi - p.resolutionBinomial K i * hr
    have hdivides (i : Fin 5) : t 0 ∣ a' i := by
      apply Ideal.mem_span_singleton.mp
      apply relation_two_mul_mem_span_one K p.n (p.n_pos 3)
      exact Ideal.mem_span_singleton.mpr ⟨b' i, hrelation i⟩
    choose z hz using hdivides
    have hvec : a' = t 0 • z := funext hz
    have ha' : p.secondDifferential K a' = t 0 • v := by
      simp only [a', map_sub, ha, p.second_third_zero, sub_zero]
    rw [hvec, map_smul] at ha'
    exact ⟨z, funext fun i => mul_left_cancel₀
      (resolutionRegularRelation_ne_zero K p.n (p.n_pos 3)) (congrFun ha' i)⟩
  · rintro ⟨w, rfl⟩
    exact p.first_second_zero K w

end CyclotomicE4.BresinskyData
