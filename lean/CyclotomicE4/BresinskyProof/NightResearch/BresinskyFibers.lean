module

public import Mathlib

/-!
# Explicit Bresinsky moves and their two-element endpoint fibers

This file proves a genuine combinatorial part of the four-generator argument.
The ten displayed endpoint monomials form a divisibility antichain, so a
move starting at an endpoint can only be the corresponding own move.
Consequently every reachable factorization belongs to the same two-element
pair. Actual equality-weight fibers are identified under an explicit
`MarkovConnected` hypothesis; neither the toric-kernel classification nor
the implication from ideal generation to that connectivity is formalized here.
-/

@[expose] public section

namespace NightResearch.BresinskyFibers

open scoped BigOperators

abbrev Factorization := Fin 4 → ℕ

def leftEndpoint (a b : Fin 4 → ℕ) : Fin 5 → Factorization :=
  ![![a 0 + b 0, 0, 0, 0],
    ![0, a 1 + b 1, 0, 0],
    ![0, 0, a 2 + b 2, 0],
    ![0, 0, 0, a 3 + b 3],
    ![a 0, 0, a 2, 0]]

def rightEndpoint (a b : Fin 4 → ℕ) : Fin 5 → Factorization :=
  ![![0, 0, b 2, a 3],
    ![a 0, 0, 0, b 3],
    ![b 0, a 1, 0, 0],
    ![0, b 1, a 2, 0],
    ![0, a 1, 0, a 3]]

def endpoint (a b : Fin 4 → ℕ) (i : Fin 5) (side : Bool) : Factorization :=
  if side then rightEndpoint a b i else leftEndpoint a b i

/-- All ten endpoints are pairwise incomparable under monomial divisibility. -/
theorem endpoint_le_iff
    (a b : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (i j : Fin 5) (s t : Bool) :
    (∀ k, endpoint a b i s k ≤ endpoint a b j t k) ↔ i = j ∧ s = t := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have ha0 := ha 0
    have ha1 := ha 1
    have ha2 := ha 2
    have ha3 := ha 3
    have hb0 := hb 0
    have hb1 := hb 1
    have hb2 := hb 2
    have hb3 := hb 3
    fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
      simp [endpoint, leftEndpoint, rightEndpoint] at h0 h1 h2 h3 ⊢ <;> omega
  · rintro ⟨rfl, rfl⟩ k
    exact le_rfl

/-- Equality after adding an arbitrary monomial forces the same endpoint
and zero offset. -/
theorem endpoint_add_eq
    (a b : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (i j : Fin 5) (s t : Bool) (w : Factorization)
    (h : endpoint a b j t + w = endpoint a b i s) :
    j = i ∧ t = s ∧ w = 0 := by
  have hle : ∀ k, endpoint a b j t k ≤ endpoint a b i s k := by
    intro k
    have hk := congrFun h k
    simp only [Pi.add_apply] at hk
    omega
  obtain ⟨rfl, rfl⟩ := (endpoint_le_iff a b ha hb j i t s).mp hle
  refine ⟨rfl, rfl, ?_⟩
  funext k
  have hk := congrFun h k
  simp only [Pi.add_apply] at hk
  change w k = 0
  omega

/-- One of the five binomial substitutions, in either direction, after
multiplication by an arbitrary monomial. -/
def Move (a b : Fin 4 → ℕ) (u v : Factorization) : Prop :=
  ∃ (i : Fin 5) (s : Bool) (w : Factorization),
    u = endpoint a b i s + w ∧ v = endpoint a b i (!s) + w

theorem own_move (a b : Fin 4 → ℕ) (i : Fin 5) (s : Bool) :
    Move a b (endpoint a b i s) (endpoint a b i (!s)) := by
  exact ⟨i, s, 0, by simp, by simp⟩

/-- An endpoint permits only its own move, with no nonzero multiplier. -/
theorem only_own_move
    (a b : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (i : Fin 5) (s : Bool) (v : Factorization)
    (h : Move a b (endpoint a b i s) v) :
    v = endpoint a b i (!s) := by
  obtain ⟨j, t, w, hu, hv⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := endpoint_add_eq a b ha hb i j s t w hu.symm
  simpa using hv

/-- The full reflexive-transitive reachable component from a left endpoint
contains only the two displayed endpoints. -/
theorem reachable_from_left
    (a b : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (i : Fin 5) (v : Factorization)
    (h : Relation.ReflTransGen (Move a b) (leftEndpoint a b i) v) :
    v = leftEndpoint a b i ∨ v = rightEndpoint a b i := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail u v _ hmove ih =>
      rcases ih with hu | hu
      · subst u
        have hv := only_own_move a b ha hb i false v hmove
        exact Or.inr (by simpa [endpoint] using hv)
      · subst u
        have hv := only_own_move a b ha hb i true v hmove
        exact Or.inl (by simpa [endpoint] using hv)

theorem endpoints_distinct
    (a b : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (i : Fin 5) : leftEndpoint a b i ≠ rightEndpoint a b i := by
  intro h
  have hle : ∀ k, endpoint a b i false k ≤ endpoint a b i true k := by
    intro k
    simp [endpoint, h]
  have impossible := ((endpoint_le_iff a b ha hb i i false true).mp hle).2
  cases impossible

theorem endpoints_coprime (a b : Fin 4 → ℕ) (i : Fin 5) (k : Fin 4) :
    min (leftEndpoint a b i k) (rightEndpoint a b i k) = 0 := by
  fin_cases i <;> fin_cases k <;> simp [leftEndpoint, rightEndpoint]

def weight (n : Fin 4 → ℕ) (u : Factorization) : ℕ :=
  ∑ k, u k * n k

theorem weight_add (n : Fin 4 → ℕ) (u v : Factorization) :
    weight n (u + v) = weight n u + weight n v := by
  simp [weight, add_mul, Finset.sum_add_distrib]

/-- External semantic hypothesis: equality of numerical weights is generated
by the five explicit Markov moves. This is not a fiber-size assumption. -/
def MarkovConnected (a b n : Fin 4 → ℕ) : Prop :=
  ∀ u v, weight n u = weight n v → Relation.ReflTransGen (Move a b) u v

/-- The actual equality-weight fiber is the displayed two-element pair,
assuming only the explicit Markov connectivity and the binomial weight
identity for this pair. Together with `endpoints_distinct`, this is fiber size 2. -/
theorem fiber_eq_pair
    (a b n : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hconnected : MarkovConnected a b n) (i : Fin 5)
    (hhomogeneous : weight n (leftEndpoint a b i) = weight n (rightEndpoint a b i))
    (v : Factorization) :
    weight n v = weight n (leftEndpoint a b i) ↔
      v = leftEndpoint a b i ∨ v = rightEndpoint a b i := by
  constructor
  · intro hweight
    exact reachable_from_left a b ha hb i v (hconnected _ _ hweight.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact hhomogeneous.symm

/-- The actual first degrees form a weighted antichain: even a translation
by an arbitrary nonnegative factorization must be the trivial translation
of the same endpoint. No degree-antichain hypothesis is assumed. -/
theorem grade_add_eq
    (a b n : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hconnected : MarkovConnected a b n)
    (hhomogeneous : ∀ i, weight n (leftEndpoint a b i) = weight n (rightEndpoint a b i))
    (i j : Fin 5) (w : Factorization)
    (h : weight n (leftEndpoint a b i) = weight n (leftEndpoint a b j) + weight n w) :
    i = j ∧ w = 0 := by
  have hweight : weight n (leftEndpoint a b j + w) = weight n (leftEndpoint a b i) := by
    rw [weight_add]
    exact h.symm
  rcases (fiber_eq_pair a b n ha hb hconnected i (hhomogeneous i)
    (leftEndpoint a b j + w)).mp hweight with hleft | hright
  · have heq : endpoint a b j false + w = endpoint a b i false := by
      simpa [endpoint] using hleft
    obtain ⟨hji, _, hw⟩ := endpoint_add_eq a b ha hb i j false false w heq
    exact ⟨hji.symm, hw⟩
  · have heq : endpoint a b j false + w = endpoint a b i true := by
      simpa [endpoint] using hright
    have impossible := (endpoint_add_eq a b ha hb i j true false w heq).2.1
    cases impossible

theorem grades_distinct
    (a b n : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hconnected : MarkovConnected a b n)
    (hhomogeneous : ∀ i, weight n (leftEndpoint a b i) = weight n (rightEndpoint a b i))
    (i j : Fin 5) (hij : i ≠ j) :
    weight n (leftEndpoint a b i) ≠ weight n (leftEndpoint a b j) := by
  intro h
  have hzero : weight n (leftEndpoint a b i) =
      weight n (leftEndpoint a b j) + weight n 0 := by
    simpa [weight] using h
  exact hij (grade_add_eq a b n ha hb hconnected hhomogeneous i j 0 hzero).1

theorem grades_not_translate
    (a b n : Fin 4 → ℕ) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hconnected : MarkovConnected a b n)
    (hhomogeneous : ∀ i, weight n (leftEndpoint a b i) = weight n (rightEndpoint a b i))
    (i j : Fin 5) (hij : i ≠ j) (w : Factorization) :
    weight n (leftEndpoint a b i) ≠
      weight n (leftEndpoint a b j) + weight n w := by
  intro h
  exact hij (grade_add_eq a b n ha hb hconnected hhomogeneous i j w h).1

end NightResearch.BresinskyFibers
