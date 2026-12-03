import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Log

namespace CyclotomicE4

noncomputable section

/-- The formal logarithm used in the manuscript. -/
def formalLog (Q : Polynomial ℂ) : PowerSeries ℂ :=
  PowerSeries.logOf (Q : PowerSeries ℂ)

/-- The manuscript's expansion of `log Q` in powers of `Q - 1`, coefficientwise. -/
theorem formalLog_coeff_expansion (Q : Polynomial ℂ) (h0 : Q.coeff 0 = 1) (m : ℕ) :
    PowerSeries.coeff m (formalLog Q) =
      finsum (fun k : ℕ => (if k = 0 then 0 else (-1 : ℂ) ^ (k + 1) / k) *
        PowerSeries.coeff m (((Q - 1 : Polynomial ℂ) : PowerSeries ℂ) ^ k)) := by
  let A : PowerSeries ℂ := ((Q - 1 : Polynomial ℂ) : PowerSeries ℂ)
  have hsubst : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero'
    (by simp [A, h0])
  rw [formalLog, PowerSeries.logOf_eq,
    show (Q : PowerSeries ℂ) - 1 = A by simp [A], PowerSeries.coeff_subst' hsubst]
  apply congrArg finsum
  funext k
  by_cases hk : k = 0 <;> simp [hk, smul_eq_mul, A]

/-- At positive indices these coefficients are the Newton sums of inverse roots.
The value at zero is the number of roots counted with multiplicity. -/
def logPowerSum (Q : Polynomial ℂ) (m : ℕ) : ℂ :=
  if m = 0 then (Q.natDegree : ℂ)
  else -(m : ℂ) * PowerSeries.coeff m (formalLog Q)

end
end CyclotomicE4
