module

public import CyclotomicE4.BresinskyProof.E4.Classification.ExponentSplits

/-! # Actual minimality under generator permutations -/

@[expose] public section
namespace E4.Classification

open Cyclotomic

theorem minimalGenerators_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (hminimal : MinimalGenerators n) : MinimalGenerators (fun i => n (e i)) := by
  intro i
  rintro ⟨u, hui, huw⟩
  apply hminimal (e i)
  refine ⟨fun j => u (e.symm j), by simpa using hui, ?_⟩
  exact (E4.weight_reindex e n u).symm.trans huw

end E4.Classification
