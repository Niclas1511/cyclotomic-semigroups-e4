import CyclotomicE4.LogDefinitions
import CyclotomicE4.Moments
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The formal logarithm computes the Newton sums of inverse roots. -/

namespace CyclotomicE4

open PowerSeries
open scoped BigOperators PowerSeries

noncomputable section

private theorem derivLog_mul_one_add_X :
    derivative ℂ (log ℂ) * (1 + X) = 1 := by
  rw [deriv_log, mul_add, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ]

private theorem derivative_logOf {f : PowerSeries ℂ} (hf : constantCoeff f = 1) :
    derivative ℂ (logOf f) = derivative ℂ f * f⁻¹ := by
  have hz : constantCoeff (f - 1) = 0 := by simp [hf]
  have hs : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' hz
  have hgeom : (derivative ℂ (log ℂ)).subst (f - 1) * f = 1 := by
    let ψ : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ := substAlgHom hs
    have h := congrArg ψ derivLog_mul_one_add_X
    have hplus : ψ (1 + X) = f := by
      dsimp only [ψ]
      rw [map_add, map_one, substAlgHom_X]
      abel
    rw [map_mul, hplus, map_one] at h
    simpa only [ψ, coe_substAlgHom] using h
  apply (eq_mul_inv_iff_mul_eq (by simp [hf])).mpr
  rw [logOf_eq, derivative_subst ℂ hs, map_sub, Derivation.map_one_eq_zero, sub_zero]
  calc
    (derivative ℂ (log ℂ)).subst (f - 1) * derivative ℂ f * f =
        ((derivative ℂ (log ℂ)).subst (f - 1) * f) * derivative ℂ f := by ring
    _ = derivative ℂ f := by rw [hgeom, one_mul]

/-- Formal logarithms turn finite products of series of constant term one into sums. -/
theorem logOf_mul_of_constantCoeff_one {f g : PowerSeries ℂ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  apply derivative.ext
  · rw [map_add, derivative_logOf hf, derivative_logOf hg, derivative_logOf hfg,
      Derivation.leibniz, PowerSeries.mul_inv_rev, smul_eq_mul, smul_eq_mul]
    have hf' : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f (by simp [hf])
    have hg' : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by simp [hg])
    calc
      (f * derivative ℂ g + g * derivative ℂ f) * (g⁻¹ * f⁻¹) =
          (f * f⁻¹) * (derivative ℂ g * g⁻¹) +
          (g * g⁻¹) * (derivative ℂ f * f⁻¹) := by ring
      _ = _ := by rw [hf', hg', one_mul, one_mul, add_comm]
  · simp [constantCoeff_logOf, hf, hg, hfg]

private theorem coeff_logOf_linear (x : ℂ) (n : ℕ) :
    -((n + 1 : ℕ) : ℂ) * coeff (n + 1) (logOf (1 - C x * X)) = x ^ (n + 1) := by
  let f : Polynomial ℂ := 1 - Polynomial.C x * Polynomial.X
  have hf0 : f.coeff 0 = 1 := by simp [f]
  have hf : (f : PowerSeries ℂ) = 1 - C x * X := by simp [f]
  have hexp := formalLog_coeff_expansion f hf0 (n + 1)
  have hz : ((1 - C x * X : PowerSeries ℂ) - 1) = C (-x) * X := by
    rw [map_neg, neg_mul]
    ring
  simp only [formalLog, hf, Polynomial.coe_sub, Polynomial.coe_one, hz, mul_pow, ← map_pow,
    coeff_C_mul, coeff_X_pow] at hexp
  rw [finsum_eq_single _ (n + 1) (fun k hk => by simp [Ne.symm hk])] at hexp
  rw [hexp, if_neg (Nat.succ_ne_zero n), if_pos rfl, mul_one]
  have hk : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc
    _ = (-1 : ℂ) ^ (n + 1) * (-x) ^ (n + 1) := by
      rw [pow_succ (-1 : ℂ) (n + 1)]
      field_simp
    _ = x ^ (n + 1) := by rw [← mul_pow]; simp

private theorem logOf_prod_linear {ι : Type*} (s : Finset ι) (β : ι → ℂ) :
    logOf (∏ j ∈ s, (1 - C (β j) * X)) = ∑ j ∈ s, logOf (1 - C (β j) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      apply derivative.ext
      · rw [derivative_logOf (f := (1 : PowerSeries ℂ)) (map_one _)]
        simp
      · simp [constantCoeff_logOf]
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        logOf_mul_of_constantCoeff_one (by simp) (by simp), ih]

/-- The logarithmic coefficients agree with the inverse-root power sums
whenever the polynomial is written as a product of normalized linear factors. -/
theorem logPowerSum_eq_rootPowerSum_of_factorization
    (Q : Polynomial ℂ) {D : ℕ} (β : Fin D → ℂ) (hdeg : Q.natDegree = D)
    (hQ : Q = ∏ j, (1 - Polynomial.C (β j) * Polynomial.X)) (n : ℕ) :
    logPowerSum Q n = rootPowerSum β n := by
  cases n with
  | zero => simp [logPowerSum, hdeg]
  | succ n =>
      have h : (Q : PowerSeries ℂ) = ∏ j, (1 - C (β j) * X) := by
        change Polynomial.coeToPowerSeries.ringHom Q = _
        rw [hQ, map_prod]
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
          Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
      simp only [logPowerSum, Nat.succ_ne_zero, if_false, formalLog, h]
      rw [logOf_prod_linear, map_sum, Finset.mul_sum, rootPowerSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [Nat.succ_eq_add_one] using coeff_logOf_linear (β i) n

/-- The logarithmic moments are the power sums of all inverse roots, counted
with multiplicity. -/
theorem logPowerSum_eq_sum_inverse_roots (Q : Polynomial ℂ) (h0 : Q.coeff 0 = 1) (m : ℕ) :
    logPowerSum Q m = ∑ j : Fin Q.roots.toList.length, (Q.roots.toList[j.val])⁻¹ ^ m := by
  classical
  have hs : Q.Splits := IsAlgClosed.splits Q
  let l := Q.roots.toList
  have hlen : Q.natDegree = l.length := by
    simpa [l] using hs.natDegree_eq_card_roots
  let α (j : Fin l.length) := l[j.val]
  let β (j : Fin l.length) := (α j)⁻¹
  have hα₀ (j : Fin l.length) : α j ≠ 0 := by
    intro hz
    have hroot := Polynomial.isRoot_of_mem_roots
      (Multiset.mem_toList.mp (List.getElem_mem (l := l) j.isLt))
    change Q.eval (α j) = 0 at hroot
    rw [hz, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hroot
    exact one_ne_zero hroot
  have hroots :
      (∏ j, (Polynomial.X - Polynomial.C (α j))) =
        (Q.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod := by
    calc
      (∏ j, (Polynomial.X - Polynomial.C (α j))) =
          (l.map (fun z => Polynomial.X - Polynomial.C z)).prod :=
        Fin.prod_univ_fun_getElem l (fun z => Polynomial.X - Polynomial.C z)
      _ = _ := Multiset.prod_map_toList _ _
  have hfactor (j : Fin l.length) :
      Polynomial.X - Polynomial.C (α j) =
        Polynomial.C (-(α j)) * (1 - Polynomial.C (β j) * Polynomial.X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]
    simp [β, hα₀ j]
    abel
  let A := Q.leadingCoeff * ∏ j, -(α j)
  let G : Polynomial ℂ := ∏ j, (1 - Polynomial.C (β j) * Polynomial.X)
  have hQ : Q = Polynomial.C A * G := by
    calc
      Q = Polynomial.C Q.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (α j)) := by
        rw [hroots]
        exact hs.eq_prod_roots
      _ = Polynomial.C A * G := by
        simp only [hfactor, Finset.prod_mul_distrib, A, G, map_mul, map_prod, mul_assoc]
  have hA : A = 1 := by
    have heval := congrArg (Polynomial.eval 0) hQ
    simpa [← Polynomial.coeff_zero_eq_eval_zero Q, h0, G, Polynomial.eval_prod] using heval.symm
  have hG : Q = G := by simpa [hA] using hQ
  exact logPowerSum_eq_rootPowerSum_of_factorization Q β hlen hG m

/-- The manuscript's power sum sₘ, including negative indices and multiplicities. -/
noncomputable def inverseRootPowerSum (Q : Polynomial ℂ) (m : ℤ) : ℂ :=
  ∑ j : Fin Q.roots.toList.length, Q.roots.toList[j.val] ^ (-m)

theorem logPowerSum_eq_inverseRootPowerSum (Q : Polynomial ℂ) (h0 : Q.coeff 0 = 1) (m : ℕ) :
    logPowerSum Q m = inverseRootPowerSum Q (m : ℤ) := by
  rw [logPowerSum_eq_sum_inverse_roots Q h0]
  simp [inverseRootPowerSum, zpow_neg, inv_pow]

/-- Unit roots yield a family of unit inverse roots indexed by the degree. -/
theorem exists_unit_rootPowerSum (Q : Polynomial ℂ) (h0 : Q.coeff 0 = 1)
    (hunit : ∀ z, Q.IsRoot z → ‖z‖ = 1) :
    ∃ β : Fin Q.natDegree → ℂ,
      (∀ i, ‖β i‖ = 1) ∧ ∀ m, logPowerSum Q m = rootPowerSum β m := by
  let l := Q.roots.toList
  have hlen : Q.natDegree = l.length := by
    simpa [l] using (IsAlgClosed.splits Q).natDegree_eq_card_roots
  let e : Fin Q.natDegree ≃ Fin l.length := finCongr hlen
  let β (j : Fin Q.natDegree) := (l[(e j).val])⁻¹
  refine ⟨β, ?_, ?_⟩
  · intro j
    have hroot : Q.IsRoot l[(e j).val] :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toList.mp (List.getElem_mem _))
    simp [β, norm_inv, hunit _ hroot]
  · intro m
    rw [logPowerSum_eq_sum_inverse_roots Q h0, rootPowerSum]
    exact (Fintype.sum_equiv e (fun j => β j ^ m) (fun j => (l[j.val])⁻¹ ^ m)
      (fun _ => rfl)).symm

end
end CyclotomicE4
