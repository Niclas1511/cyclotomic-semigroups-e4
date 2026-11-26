import CyclotomicE4.Definitions

namespace CyclotomicE4

/-- Theorem 1.8.
Let M be a cyclotomic numerical semigroup with embedding dimension e(M) = 4.
Then M is a complete intersection.
-/
theorem cyclotomic_embedding_dimension_four_is_complete_intersection
    (K : Type*) [Field K] (M : NumericalSemigroup)
    (hcyclotomic : M.IsCyclotomic) (hembedding : M.embeddingDimension = 4) :
    M.IsCompleteIntersection K := by sorry

end CyclotomicE4
