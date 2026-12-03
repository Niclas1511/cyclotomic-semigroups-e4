import CyclotomicE4.Solution

namespace CyclotomicE4

/-- Theorem 1.8 with the same public name as the Comparator challenge. -/
theorem cyclotomic_embedding_dimension_four_is_complete_intersection
    (K : Type*) [Field K] (M : NumericalSemigroup)
    (hcyclotomic : M.IsCyclotomic) (hembedding : M.embeddingDimension = 4) :
    M.IsCompleteIntersection K :=
  Solution.cyclotomic_embedding_dimension_four_is_complete_intersection
    K M hcyclotomic hembedding

end CyclotomicE4
