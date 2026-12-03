import CyclotomicE4.Numerator

namespace CyclotomicE4

/-- A presentation by three binomials in numbered coordinates gives a
presentation by three binomials indexed by the intrinsic minimal generators. -/
theorem NumberedGenerators.isCompleteIntersection_of_numbered_binomials
    (K : Type*) [Field K] {M : NumericalSemigroup} {n : Fin 4 → ℕ}
    (hnum : NumberedGenerators M n) (g : Fin 3 → MvPolynomial (Fin 4) K)
    (hbin : ∀ i, ∃ u v : Fin 4 →₀ ℕ, u ≠ v ∧
      g i = MvPolynomial.monomial u 1 - MvPolynomial.monomial v 1)
    (hspan : RingHom.ker (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => (Polynomial.X : Polynomial K) ^ n i)) = Ideal.span (Set.range g)) :
    M.IsCompleteIntersection K := by
  classical
  obtain ⟨e, he⟩ := hnum
  have hdim : M.embeddingDimension = 4 := by
    simpa [NumericalSemigroup.embeddingDimension] using Nat.card_congr e.symm
  let q : Fin (M.embeddingDimension - 1) ≃ Fin 3 := finCongr (by rw [hdim])
  let r := MvPolynomial.renameEquiv K e
  let g' := fun i => r (g (q i))
  refine ⟨g', ?_, ?_⟩
  · intro i
    obtain ⟨u, v, huv, hgi⟩ := hbin (q i)
    exact ⟨Finsupp.mapDomain e u, Finsupp.mapDomain e v,
      fun h => huv (Finsupp.mapDomain_injective e.injective h), by
        simp [g', r, hgi, MvPolynomial.rename_monomial]⟩
  · have heval : (M.presentationMap K).toRingHom.comp r.toRingHom =
        MvPolynomial.eval₂Hom Polynomial.C (fun i => (Polynomial.X : Polynomial K) ^ n i) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [r, NumericalSemigroup.presentationMap]
      · intro i
        simp [r, NumericalSemigroup.presentationMap, ← he i]
    have hmap := congrArg (Ideal.map r.toRingHom) hspan
    change Ideal.map r.toRingHom (RingHom.ker (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => (Polynomial.X : Polynomial K) ^ n i))) = _ at hmap
    rw [← heval, ← RingHom.comap_ker, Ideal.map_comap_of_surjective r.toRingHom r.surjective,
      Ideal.map_span] at hmap
    change M.definingIdeal K = Ideal.span (r.toRingHom '' Set.range g) at hmap
    rw [hmap]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := q.surjective j
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨g (q i), ⟨q i, rfl⟩, rfl⟩

end CyclotomicE4
