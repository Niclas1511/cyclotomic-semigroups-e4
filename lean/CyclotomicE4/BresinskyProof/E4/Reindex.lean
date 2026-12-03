module

public import CyclotomicE4.BresinskyProof.Cyclotomic.Stretched.Definitions

/-! # Renaming the four generators leaves the actual semigroup unchanged -/

@[expose] public section
namespace E4

open Cyclotomic Cyclotomic.Stretched

/-- The same actual weight under the inverse renaming of exponent vectors. -/
theorem weight_reindex (e : Fin 4 ≃ Fin 4) (n u : Fin 4 → ℕ) :
    Cyclotomic.weight (fun i => n (e i)) u =
      Cyclotomic.weight n (fun j => u (e.symm j)) := by
  unfold Cyclotomic.weight
  exact Fintype.sum_equiv e _ _ (fun i => by simp)

theorem generated_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ) (d : ℕ) :
    Generated (fun i => n (e i)) d ↔ Generated n d := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨fun j => u (e.symm j), (weight_reindex e n u).symm.trans hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun i => u (e i), ?_⟩
    rw [weight_reindex]
    simpa using hu

theorem cofinite_reindex (e : Fin 4 ≃ Fin 4) (n : Fin 4 → ℕ)
    (hcofinite : CofiniteGenerated n) : CofiniteGenerated (fun i => n (e i)) := by
  change {d | ¬ Generated (fun i => n (e i)) d}.Finite
  simpa only [CofiniteGenerated, generated_reindex] using hcofinite

end E4
