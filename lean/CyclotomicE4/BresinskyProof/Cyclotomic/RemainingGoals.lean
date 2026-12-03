module

public import CyclotomicE4.BresinskyProof.Cyclotomic.Factorization
public import CyclotomicE4.BresinskyProof.Cyclotomic.Algebra

/-! Narrow e4 adapter: genuine minimality and numerical cofiniteness.
No unrelated conjecture-goal definitions or two-degree theorems are imported. -/

@[expose] public section
namespace Cyclotomic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def MinimalGenerators (n : ι → ℕ) : Prop :=
  ∀ i, ¬ ∃ u : ι → ℕ, u i = 0 ∧ weight n u = n i

def CofiniteGenerated (n : ι → ℕ) : Prop := {d | ¬ Generated n d}.Finite

end Cyclotomic
