import CyclotomicE4.Definitions
import Mathlib

/-! Exponent vectors and the notation of Section 2 of the manuscript. -/
namespace CyclotomicE4

/-- Weighted degree of a monomial in the four variables (x,y,z,w). -/
def weightedDegree (n u : Fin 4 → ℕ) : ℕ := ∑ i, u i * n i

theorem weightedDegree_add (n u v : Fin 4 → ℕ) :
    weightedDegree n (u + v) = weightedDegree n u + weightedDegree n v := by
  simp [weightedDegree, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The fiber consists of all exponent vectors of the given weighted degree. -/
def fiber (n : Fin 4 → ℕ) (m : ℕ) : Set (Fin 4 → ℕ) :=
  {u | weightedDegree n u = m}

/-- Left exponent vectors of Bresinsky's five binomials, in paper order. -/
def leftExponents (a b : Fin 4 → ℕ) (i : Fin 5) : Fin 4 → ℕ :=
  (![![a 0 + b 0, 0, 0, 0], ![0, a 1 + b 1, 0, 0],
     ![0, 0, a 2 + b 2, 0], ![0, 0, 0, a 3 + b 3], ![a 0, 0, a 2, 0]]
    : Fin 5 → Fin 4 → ℕ) i

/-- Right exponent vectors of Bresinsky's five binomials, in paper order. -/
def rightExponents (a b : Fin 4 → ℕ) (i : Fin 5) : Fin 4 → ℕ :=
  (![![0, 0, b 2, a 3], ![a 0, 0, 0, b 3],
     ![b 0, a 1, 0, 0], ![0, b 1, a 2, 0], ![0, a 1, 0, a 3]]
    : Fin 5 → Fin 4 → ℕ) i

/-- Positive homogeneous exponents in Bresinsky's presentation.
The existence of this data and its Markov property are separate statements. -/
structure BresinskyData where
  n : Fin 4 → ℕ
  a : Fin 4 → ℕ
  b : Fin 4 → ℕ
  n_pos : ∀ i, 0 < n i
  a_pos : ∀ i, 0 < a i
  b_pos : ∀ i, 0 < b i
  homogeneous : ∀ i : Fin 5,
    weightedDegree n (leftExponents a b i) = weightedDegree n (rightExponents a b i)

namespace BresinskyData

variable (p : BresinskyData)

abbrev left := leftExponents p.a p.b
abbrev right := rightExponents p.a p.b
def degree (i : Fin 5) : ℕ := weightedDegree p.n (p.left i)

/-- The four monomials (m_1,m_2,m_3,m_4) in the displayed cycle. -/
def cycleMonomial (i : Fin 4) : Fin 4 → ℕ :=
  (![![p.a 0 + p.b 0, 0, 0, p.b 3], ![p.b 0, p.a 1 + p.b 1, 0, 0],
     ![0, p.b 1, p.a 2 + p.b 2, 0], ![0, 0, p.b 2, p.a 3 + p.b 3]]
    : Fin 4 → Fin 4 → ℕ) i

def cycleDegree : ℕ := weightedDegree p.n (p.cycleMonomial 0)

/-- The symmetric edge relation of the fiber graph. Homogeneity preserves each fiber. -/
def Adj (s t : Fin 4 → ℕ) : Prop :=
  ∃ (i : Fin 5) (w : Fin 4 → ℕ),
    (s = w + p.left i ∧ t = w + p.right i) ∨
    (s = w + p.right i ∧ t = w + p.left i)

/-- Each nonempty fiber is connected by the indicated binomial moves. -/
def Markov : Prop :=
  ∀ ⦃s t : Fin 4 → ℕ⦄, weightedDegree p.n s = weightedDegree p.n t →
    Relation.ReflTransGen p.Adj s t

end BresinskyData
end CyclotomicE4
