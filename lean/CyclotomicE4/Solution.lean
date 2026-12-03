import CyclotomicE4.PaperDegrees
import CyclotomicE4.SymmetricGaps

namespace CyclotomicE4.Solution

/-- Lemmas 2.12 and 2.23 give incompatible bounds for the same six degrees. -/
theorem noncyclotomic_of_bresinsky_presentation (M : NumericalSemigroup) (p : BresinskyData)
    (hgen : Generates M p.n) (hmarkov : p.Markov) : ¬ M.IsCyclotomic := by
  intro hcyclotomic
  exact (not_lt_of_ge (p.paper_sum_selectedDegree_sq_le M hgen hmarkov hcyclotomic))
    (p.paper_topDegree_sq_lt_sum M hgen hmarkov)

/-- Theorem 1.8.
Let M be a cyclotomic numerical semigroup with embedding dimension e(M) = 4.
Then M is a complete intersection.
-/
theorem cyclotomic_embedding_dimension_four_is_complete_intersection
    (K : Type*) [Field K] (M : NumericalSemigroup)
    (hcyclotomic : M.IsCyclotomic) (hembedding : M.embeddingDimension = 4) :
    M.IsCompleteIntersection K := by
  classical
  by_contra hnot
  obtain ⟨p, hnumbered, hspan⟩ := bresinsky_classification K M
    (fun _ hm => (cyclotomic_is_symmetric M hcyclotomic).mem_iff_sub_not_mem hm)
    hembedding hnot
  have hgen : Generates M p.n := hnumbered.generates
  have hmarkov := p.markov_of_span K hspan
  exact noncyclotomic_of_bresinsky_presentation M p hgen hmarkov hcyclotomic

end CyclotomicE4.Solution
