module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation

/-!
# The finite support part of Bresinsky's four-variable classification

These theorems prove the actual finite combinatorics. They do NOT derive
the hypotheses from symmetry or from the non-CI assumption. That intrinsic
semigroup reduction is still a separate required step.

A critical relation with three-variable support omits exactly one variable.
No variable common to all four relations means the omission map is surjective.
The nondegenerate support pattern has no fixed point and no two-cycle.
-/

@[expose] public section
namespace E4.Classification

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048

/-- The canonical omitted variable in the Bresinsky row order. -/
def canonicalOmission : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- No variable occurs in all rows iff every variable is omitted somewhere. -/
theorem no_common_variable_iff_surjective {α : Type*} (missing : α → α) :
    (∀ j, ¬ ∀ i, j ≠ missing i) ↔ Function.Surjective missing := by
  classical
  constructor
  · intro h j
    obtain ⟨i, hi⟩ := not_forall.mp (h j)
    exact ⟨i, (not_ne_iff.mp hi).symm⟩
  · intro h j hall
    obtain ⟨i, hi⟩ := h j
    exact hall i hi.symm

/-- Complete finite classification of a nondegenerate omission map.
The existential is over the actual 24 permutations, with no oracle. -/
theorem support_pattern_is_bresinsky :
    ∀ missing : Fin 4 → Fin 4,
      Function.Bijective missing →
      (∀ i, missing i ≠ i) →
      (∀ i, missing (missing i) ≠ i) →
      ∃ e : Equiv.Perm (Fin 4),
        ∀ i, missing (e i) = e (canonicalOmission i) := by
  decide

/-- Among derangements, a two-cycle forces exactly two disjoint pairs. -/
theorem support_pattern_degenerate_pairs :
    ∀ missing : Fin 4 → Fin 4,
      Function.Bijective missing →
      (∀ i, missing i ≠ i) →
      (∃ i, missing (missing i) = i) →
      ∀ j, missing (missing j) = j := by
  decide

/-- The canonical right-hand supports are exactly the two other variables. -/
def canonicalRightSupport (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ \ {i, canonicalOmission i}

theorem canonical_right_supports :
    canonicalRightSupport 0 = {2, 3} ∧
    canonicalRightSupport 1 = {0, 3} ∧
    canonicalRightSupport 2 = {0, 1} ∧
    canonicalRightSupport 3 = {1, 2} := by
  decide

/-- A two-coordinate right-hand support, excluding its left variable,
omits precisely one additional variable. This is a sixteen-case row check. -/
theorem two_support_has_omission :
    ∀ (i : Fin 4) (mask : Fin 4 → Bool),
      mask i = false →
      (Finset.univ.filter (fun j => mask j = true)).card = 2 →
      ∃ missing, missing ≠ i ∧
        ∀ j, mask j = true ↔ j ≠ i ∧ j ≠ missing := by
  decide

/-- The omission map is constructed from the actual positive exponents;
the exponents are arbitrary natural numbers, with no finite search bound. -/
theorem omission_map_of_two_right_variables (w : Fin 4 → Fin 4 → ℕ)
    (hself : ∀ i, w i i = 0)
    (hcard : ∀ i, (Finset.univ.filter (fun j => 0 < w i j)).card = 2) :
    ∃ missing : Fin 4 → Fin 4,
      (∀ i, missing i ≠ i) ∧
      ∀ i j, 0 < w i j ↔ j ≠ i ∧ j ≠ missing i := by
  classical
  have hrow : ∀ i, ∃ missing, missing ≠ i ∧
      ∀ j, 0 < w i j ↔ j ≠ i ∧ j ≠ missing := by
    intro i
    simpa only [decide_eq_true_eq] using
      two_support_has_omission i (fun j => decide (0 < w i j))
        (by simp [hself]) (by simpa using hcard i)
  choose missing hne hsupport using hrow
  exact ⟨missing, hne, hsupport⟩

/-- The absence of a common variable in the whole critical binomials
forces every variable to be hit by the actual omission map. -/
theorem omission_surjective_of_no_common_variable
    (w : Fin 4 → Fin 4 → ℕ) (missing : Fin 4 → Fin 4)
    (hsupport : ∀ i j, 0 < w i j ↔ j ≠ i ∧ j ≠ missing i)
    (hcommon : ∀ j, ∃ i, j ≠ i ∧ w i j = 0) :
    Function.Surjective missing := by
  intro j
  obtain ⟨i, hji, hij⟩ := hcommon j
  have hjmiss : j = missing i := by
    by_contra hne
    have hpos := (hsupport i j).mpr ⟨hji, hne⟩
    exact (Nat.ne_of_gt hpos) hij
  exact ⟨i, hjmiss.symm⟩

/-- A directed graph on three vertices with no loops, two-cycles or
three-cycles admits an ordering in which every dependency is earlier.
Only finite Boolean support data are computed; coefficients remain unbounded. -/
theorem three_vertex_dependencies_triangular :
    ∀ dep : Fin 3 → Fin 3 → Bool,
      (∀ i, dep i i = false) →
      (∀ i j, i ≠ j → ¬ (dep i j = true ∧ dep j i = true)) →
      (∀ i j k, i ≠ j → j ≠ k → k ≠ i →
        ¬ (dep i j = true ∧ dep j k = true ∧ dep k i = true)) →
      ∃ e : Equiv.Perm (Fin 3),
        ∀ i j, dep (e i) (e j) = true → j < i := by
  decide

end E4.Classification

