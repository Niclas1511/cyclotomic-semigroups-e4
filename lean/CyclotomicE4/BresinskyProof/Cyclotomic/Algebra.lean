module

public import Mathlib

/-! Genuine complete intersection: an actual regular sequence generating
the entire toric kernel. This is not a numerical surrogate. -/

@[expose] public section
namespace Cyclotomic

variable {K : Type*} [Field K]

/-- The intended algebraic conclusion, using the standard regular-sequence
notion from mathlib. No theorem asserting this for two Euler degrees is assumed. -/
def HasCompleteIntersectionPresentation {ι : Type*} [Fintype ι]
    (n : ι → ℕ) : Prop :=
  ∃ rs : List (MvPolynomial ι K),
    rs.length + 1 = Fintype.card ι ∧
    Ideal.ofList rs = RingHom.ker
      (MvPolynomial.eval₂Hom (Polynomial.C : K →+* Polynomial K)
        (fun i => Polynomial.X ^ n i)) ∧
    RingTheory.Sequence.IsRegular (MvPolynomial ι K) rs

end Cyclotomic
