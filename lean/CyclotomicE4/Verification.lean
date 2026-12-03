import CyclotomicE4.Challenge
import CyclotomicE4.PaperDegrees
import CyclotomicE4.PaperFibers
import CyclotomicE4.Solution
import Lean.Util.CollectAxioms

/-! Manuscript coverage and regression checks run by `lake build`. -/

namespace CyclotomicE4

open Lean Elab Command in
run_cmd do
  let challenge := ``cyclotomic_embedding_dimension_four_is_complete_intersection
  let solution := ``Solution.cyclotomic_embedding_dimension_four_is_complete_intersection
  let manuscript : List (String × List Name) := [
    ("1.8", [solution]),
    ("2.1", [``BresinskyData.relation_fiber, ``BresinskyData.degree_injective,
      ``BresinskyData.left_right_disjoint, ``BresinskyData.left_ne_right]),
    ("2.2", [``BresinskyData.relation_difference_not_mem]),
    ("2.3", [``BresinskyData.cycle_graph]),
    ("2.4", [``BresinskyData.cycle_difference_unique, ``BresinskyData.cycle_last_difference_not_mem]),
    ("2.6", [``BresinskyData.selectedDegree_injective, ``BresinskyData.positive_difference_subsingleton]),
    ("2.7", [``BresinskyData.barucci_froberg_sahin,
      ``BresinskyData.resolutionQuotientEquivSemigroupRing]),
    ("2.8", [``BresinskyData.paper_topDegree_eq]),
    ("2.10", [``BresinskyData.paper_twice_topDegree, ``one_sub_X_pow_three_dvd_hilbertNumerator]),
    ("2.11", [``cycleDegree_sum, ``topDegree_eq_fifth_add_cycle]),
    ("2.12", [``BresinskyData.paper_topDegree_sq_lt_sum]),
    ("2.14", [``coeff_hilbertNumerator_eq_faceSum]),
    ("2.15", [``coeff_hilbertNumerator_sub_one_eq_zero]),
    ("2.16", [``formalLog_support, ``logPowerSum_support, ``formalLog_coeff_expansion]),
    ("2.17", [``BresinskyData.multipleFactorizations_eq]),
    ("2.18", [``BresinskyData.multipleFactorizations_add_eq]),
    ("2.19", [``BresinskyData.selectedDegree_not_mem_multiple_add]),
    ("2.20", [``BresinskyData.selectedDegree_inverse_root_moments]),
    ("2.21", [``inner_rootVector, ``rootPowerSum_zero]),
    ("2.22", [``bessel_orthogonal]),
    ("2.23", [``BresinskyData.paper_sum_selectedDegree_sq_le_of_unit_roots]),
    ("(2.1)", [``bresinsky_hilbert_numerator]),
    ("(2.2)", [``one_sub_X_mul_hilbertNumerator]),
    ("Bresinsky's classification", [``bresinsky_classification]),
    ("Cyclotomic factors of the numerator", [``neg_hilbertNumerator_cyclotomic_product,
      ``hilbertNumerator_roots_of_unity]),
    ("Inverse-root moments", [``logPowerSum_eq_sum_inverse_roots])]
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for (number, declarations) in manuscript do
    for decl in declarations do
      let axioms ← collectAxioms decl
      for axiomName in axioms do
        unless permitted.contains axiomName do
          throwError "{number}: {decl} depends on unpermitted axiom {axiomName}"
  liftTermElabM do
    let reference ← getConstInfo challenge
    let proof ← getConstInfo solution
    unless reference.levelParams.length == proof.levelParams.length do
      throwError "Theorem 1.8 has different universe parameters from the challenge"
    let levels := reference.levelParams.map Level.param
    let expected ← Meta.inferType (mkConst challenge levels)
    let actual ← Meta.inferType (mkConst solution levels)
    unless ← Meta.isDefEq expected actual do
      throwError "Theorem 1.8 has a different type from the challenge"

end CyclotomicE4
