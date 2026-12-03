import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The power-sum and Bessel step

We work with a list of inverse roots indexed by Fin D, retaining the
multiplicities. The results below are the metric part of the argument.
-/

open scoped BigOperators InnerProductSpace

namespace CyclotomicE4

/-- The power sum of the inverse roots, with multiplicities. -/
noncomputable def rootPowerSum {D : ℕ} (β : Fin D → ℂ) (n : ℕ) : ℂ :=
  ∑ j, β j ^ n

/-- The vector of powers of the inverse roots, in the Euclidean norm. -/
noncomputable def rootVector {D : ℕ} (β : Fin D → ℂ) (n : ℕ) :
    EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 (fun j => β j ^ n)

@[simp]
theorem rootPowerSum_zero {D : ℕ} (β : Fin D → ℂ) : rootPowerSum β 0 = D := by
  simp [rootPowerSum]

/-- Proposition 2.21. Inner products of root vectors are power sums. -/
theorem inner_rootVector {D : ℕ} (β : Fin D → ℂ) (hβ : ∀ j, ‖β j‖ = 1)
    {a b : ℕ} (hab : a ≤ b) :
    ⟪rootVector β a, rootVector β b⟫_ℂ = rootPowerSum β (b - a) := by
  rw [rootVector, rootVector, PiLp.inner_apply, rootPowerSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply']
  change starRingEnd ℂ (β j ^ a) * β j ^ b = β j ^ (b - a)
  have hunit : starRingEnd ℂ (β j ^ a) * β j ^ a = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow, hβ]
    simp
  calc
    starRingEnd ℂ (β j ^ a) * β j ^ b =
        (starRingEnd ℂ (β j ^ a) * β j ^ a) * β j ^ (b - a) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
    _ = β j ^ (b - a) := by rw [hunit, one_mul]

theorem norm_rootVector_sq {D : ℕ} (β : Fin D → ℂ) (hβ : ∀ j, ‖β j‖ = 1) (n : ℕ) :
    ‖rootVector β n‖ ^ 2 = D := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, inner_rootVector β hβ le_rfl,
    Nat.sub_self, rootPowerSum_zero]
  simp

/-- Lemma 2.22. Bessel's inequality for pairwise orthogonal nonzero vectors. -/
theorem bessel_orthogonal {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : ι → E)
    (hv : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0)
    (hne : ∀ i, v i ≠ 0) (w : E) :
    ∑ i, ‖⟪w, v i⟫_ℂ‖ ^ 2 / ‖v i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  let u (i : ι) : E := (((‖v i‖ : ℝ) : ℂ)⁻¹) • v i
  have hpos (i : ι) : 0 < ‖v i‖ := norm_pos_iff.mpr (hne i)
  have hu : Orthonormal ℂ u := by
    constructor
    · intro i
      simp [u, norm_smul, inv_mul_cancel₀ (hpos i).ne']
    · intro i j hij
      simp [u, inner_smul_left, inner_smul_right, hv hij]
  have hscore (i : ι) :
      ‖⟪u i, w⟫_ℂ‖ ^ 2 = ‖⟪w, v i⟫_ℂ‖ ^ 2 / ‖v i‖ ^ 2 := by
    rw [norm_inner_symm (𝕜 := ℂ) (u i) w]
    simp [u, inner_smul_right, div_eq_mul_inv, mul_pow, inv_pow, mul_comm]
  simpa only [hscore] using hu.sum_inner_products_le (s := Finset.univ) w

/-- Lemma 2.23. Six power sums with vanishing pairwise difference moments
satisfy the paper's degree-square inequality. -/
theorem sum_degree_sq_le {D : ℕ} (β : Fin D → ℂ) (hβ : ∀ j, ‖β j‖ = 1)
    (d : Fin 6 → ℕ) (hmoment : ∀ i, ‖rootPowerSum β (d i)‖ = d i)
    (hdiff : ∀ i j, i ≠ j →
      rootPowerSum β (max (d i) (d j) - min (d i) (d j)) = 0) :
    ∑ i, d i ^ 2 ≤ D ^ 2 := by
  by_cases hD : D = 0
  · subst D
    have hd (i : Fin 6) : d i = 0 := by
      have h := hmoment i
      rw [show rootPowerSum β (d i) = 0 by simp [rootPowerSum], norm_zero] at h
      exact_mod_cast h.symm
    simp [hd]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hv : Pairwise fun i j : Fin 6 => ⟪rootVector β (d i), rootVector β (d j)⟫_ℂ = 0 := by
    intro i j hij
    rcases le_total (d i) (d j) with h | h
    · rw [inner_rootVector β hβ h]
      simpa [max_eq_right h, min_eq_left h] using hdiff i j hij
    · rw [← inner_conj_symm, inner_rootVector β hβ h]
      simp [show rootPowerSum β (d i - d j) = 0 by
        simpa [max_eq_left h, min_eq_right h] using hdiff i j hij]
  have hne (i : Fin 6) : rootVector β (d i) ≠ 0 := by
    intro h
    have hs := norm_rootVector_sq β hβ (d i)
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hs
    exact hDpos.ne' hs.symm
  have h := bessel_orthogonal (fun i => rootVector β (d i)) hv hne (rootVector β 0)
  simp_rw [inner_rootVector β hβ (Nat.zero_le _), Nat.sub_zero,
    hmoment, norm_rootVector_sq β hβ] at h
  rw [← Finset.sum_div, div_le_iff₀ hDpos, ← pow_two] at h
  exact_mod_cast h

end CyclotomicE4
