import CyclotomicE4.BinomialCIRename
import CyclotomicE4.BresinskyProof.Cyclotomic.Algebra
import CyclotomicE4.BresinskyProof.E4.Classification.BinomialKernel

/-! Choosing homogeneous binomials as generators of a toric ideal. -/

namespace CyclotomicE4

open MvPolynomial
open scoped Classical

noncomputable section

variable (K : Type*) [Field K]

private abbrev R := MvPolynomial (Fin 4) K
private abbrev Exponent := Fin 4 →₀ ℕ

/-- The normalized equal-weight binomials of the indicated positive grading. -/
def weightedBinomials (n : Fin 4 → ℕ) : Set (R K) :=
  {f | ∃ a b : Exponent, Finsupp.weight n a = Finsupp.weight n b ∧
    f = monomial a 1 - monomial b 1}

private def positiveProducts (n : Fin 4 → ℕ) : Set (R K) :=
  {f | ∃ (u : Exponent) (b : R K), u ≠ 0 ∧ b ∈ weightedBinomials K n ∧
    f = monomial u 1 * b}

private abbrev positiveSpan (n : Fin 4 → ℕ) : Submodule K (R K) :=
  Submodule.span K (positiveProducts K n)

private theorem monomial_mul_smul (a : K) (u v : Exponent) (f : R K) :
    monomial u 1 * (monomial v a * f) = a • (monomial (u + v) 1 * f) := by
  rw [← mul_assoc, monomial_mul, one_mul, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]

private theorem positive_monomial_mul_mem (n : Fin 4 → ℕ) {f : R K}
    (hf : f ∈ Ideal.span (weightedBinomials K n)) :
    ∀ u : Exponent, u ≠ 0 → monomial u 1 * f ∈ positiveSpan K n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    exact fun u hu => Submodule.subset_span ⟨u, f, hu, hf, rfl⟩
  | zero => simp
  | add f g _ _ ihf ihg =>
    intro u hu
    rw [mul_add]
    exact (positiveSpan K n).add_mem (ihf u hu) (ihg u hu)
  | smul r f _ ih =>
    intro u hu
    change monomial u 1 * (r * f) ∈ positiveSpan K n
    induction r using MvPolynomial.induction_on' with
    | add r s hr hs =>
      simp only [add_mul, mul_add]
      exact (positiveSpan K n).add_mem hr hs
    | monomial v a =>
      have huv : u + v ≠ 0 := fun h => hu ((Finsupp.add_eq_zero_iff u v).1 h).1
      rw [monomial_mul_smul]
      exact (positiveSpan K n).smul_mem a (ih _ huv)

/-- Multiplication on the quotient by positive-weight multiples only retains
the constant coefficient of the multiplier when acting on the ideal. -/
private theorem quotient_mul_eq_smul (n : Fin 4 → ℕ) (r : R K) {f : R K}
    (hf : f ∈ Ideal.span (weightedBinomials K n)) :
    (positiveSpan K n).mkQ (r * f) =
      constantCoeff r • (positiveSpan K n).mkQ f := by
  induction r using MvPolynomial.induction_on' with
  | add r s hr hs => simp only [add_mul, map_add, hr, hs, add_smul]
  | monomial u a =>
    rw [constantCoeff_monomial]
    by_cases hu : u = 0
    · subst u
      rw [if_pos rfl, ← C_apply, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul]
    · rw [if_neg hu, zero_smul]
      have hp := positive_monomial_mul_mem K n hf u hu
      have hs : monomial u a * f = a • (monomial u 1 * f) := by
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hs ▸ (positiveSpan K n).smul_mem a hp)

private theorem span_quotient_image (n : Fin 4 → ℕ) (S : Set (R K))
    (hS : Ideal.span S = Ideal.span (weightedBinomials K n)) :
    Submodule.span K ((positiveSpan K n).mkQ '' S) =
      ((Ideal.span S).restrictScalars K).map (positiveSpan K n).mkQ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact Submodule.mem_map.mpr ⟨f, Ideal.subset_span hf, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    change f ∈ Ideal.span S at hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact Submodule.subset_span ⟨f, hf, rfl⟩
    | zero => simp
    | add f g _ _ ihf ihg =>
      rw [map_add]
      exact Submodule.add_mem _ ihf ihg
    | smul r f hf ih =>
      change (positiveSpan K n).mkQ (r * f) ∈ _
      rw [quotient_mul_eq_smul K n r (hS ▸ hf)]
      exact Submodule.smul_mem _ _ ih

private theorem binomial_homogeneous (n : Fin 4 → ℕ) {f : R K}
    (hf : f ∈ weightedBinomials K n) :
    ∃ d : ℕ, f.IsWeightedHomogeneous n d := by
  obtain ⟨a, b, hab, rfl⟩ := hf
  refine ⟨Finsupp.weight n a, (weightedHomogeneousSubmodule K n _).sub_mem ?_ ?_⟩
  · exact isWeightedHomogeneous_monomial _ _ _ rfl
  · exact isWeightedHomogeneous_monomial _ _ _ hab.symm

private theorem component_mem_of_span_quotient (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i) (S : Set (R K)) (hSB : S ⊆ weightedBinomials K n)
    (hspan : Submodule.span K ((positiveSpan K n).mkQ '' S) =
      Submodule.span K ((positiveSpan K n).mkQ '' weightedBinomials K n)) :
    Ideal.span S = Ideal.span (weightedBinomials K n) := by
  let J := Ideal.span S
  let P := positiveSpan K n
  have hlo (d : ℕ) : ∀ f ∈ weightedBinomials K n, f.IsWeightedHomogeneous n d → f ∈ J := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hf hfd
      have hfQ : P.mkQ f ∈ Submodule.span K (P.mkQ '' S) := by
        rw [hspan]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
      rw [← Submodule.map_span] at hfQ
      obtain ⟨g, hg, heq⟩ := Submodule.mem_map.mp hfQ
      have hfg : f - g ∈ P := by
        apply (Submodule.Quotient.mk_eq_zero _).1
        change P.mkQ (f - g) = 0
        rw [map_sub, heq, sub_self]
      let proj := weightedHomogeneousComponent (R := K) n d
      have hgJ : proj g ∈ J := by
        clear heq hfg
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨e, he⟩ := binomial_homogeneous K n (hSB hg)
          change weightedHomogeneousComponent n d g ∈ J
          rw [weightedHomogeneousComponent_of_mem he]
          split_ifs
          · exact Ideal.subset_span hg
          · exact J.zero_mem
        | zero => simp
        | add g h _ _ ihg ihh => exact (map_add proj g h) ▸ J.add_mem ihg ihh
        | smul a g _ ihg =>
          rw [map_smul]
          exact (J.restrictScalars K).smul_mem a ihg
      have hproject (r : R K) (hr : r ∈ P) : proj r ∈ J := by
        induction hr using Submodule.span_induction with
        | mem r hr =>
          obtain ⟨u, b, hu, hb, rfl⟩ := hr
          obtain ⟨e, he⟩ := binomial_homogeneous K n hb
          have hhom : (monomial u (1 : K) * b).IsWeightedHomogeneous n (Finsupp.weight n u + e) :=
            (isWeightedHomogeneous_monomial _ _ _ rfl).mul he
          change weightedHomogeneousComponent n d (monomial u 1 * b) ∈ J
          rw [weightedHomogeneousComponent_of_mem hhom]
          split_ifs with h
          · have hpos : 0 < Finsupp.weight n u := by
              obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
                by_contra! hz
                exact hu (Finsupp.ext fun i => by simpa using hz i)
              exact (hn i).trans_le (Finsupp.le_weight_of_ne_zero' n hi)
            have hlt : e < d := by omega
            exact J.mul_mem_left _ (ih e hlt b hb he)
          · exact J.zero_mem
        | zero => simp
        | add g h _ _ ihg ihh => exact (map_add proj g h) ▸ J.add_mem ihg ihh
        | smul a g _ ihg =>
          rw [map_smul]
          exact (J.restrictScalars K).smul_mem a ihg
      have hsum := J.add_mem (hproject _ hfg) hgJ
      rw [← map_add, sub_add_cancel] at hsum
      exact hfd.weightedHomogeneousComponent_same ▸ hsum
  refine le_antisymm (Ideal.span_mono hSB) (Ideal.span_le.mpr ?_)
  intro f hf
  obtain ⟨d, hd⟩ := binomial_homogeneous K n hf
  exact hlo d f hf hd

/-- A positively graded ideal generated by normalized equal-weight binomials
admits a normalized binomial presentation with at most as many generators
as any finite presentation. Every selected binomial is nonzero. -/
theorem exists_binomial_generators_le (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    {k : ℕ} (g : Fin k → R K)
    (hg : Ideal.span (Set.range g) = Ideal.span (weightedBinomials K n)) :
    ∃ l ≤ k, ∃ b : Fin l → R K,
      (∀ i, b i ∈ weightedBinomials K n ∧ b i ≠ 0) ∧
      Ideal.span (Set.range b) = Ideal.span (weightedBinomials K n) := by
  let q := (positiveSpan K n).mkQ
  let Q := Submodule.span K (q '' weightedBinomials K n)
  have hQ : Q = Submodule.span K (Set.range (q ∘ g)) := by
    rw [Set.range_comp]
    exact (span_quotient_image K n _ rfl).trans (by
      rw [← hg]
      exact (span_quotient_image K n _ hg).symm)
  haveI : Module.Finite K Q := by
    rw [hQ]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  have hcard : Module.finrank K Q ≤ k := by
    rw [hQ]
    simpa [Set.finrank] using (finrank_range_le_card (R := K) (q ∘ g))
  obtain ⟨c, hc, hsc, hindep⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (q '' weightedBinomials K n)
  choose b hb hqb using hc
  refine ⟨Module.finrank K Q, hcard, b, fun i => ⟨hb i, ?_⟩, ?_⟩
  · intro h0
    have hz : c i = 0 := by rw [← hqb i, h0, map_zero]
    exact hindep.ne_zero i hz
  · apply component_mem_of_span_quotient K n hn _ (Set.range_subset_iff.mpr hb)
    rw [← Set.range_comp]
    have hcomp : q ∘ b = c := funext hqb
    rw [hcomp]
    exact hsc

/-- If three equations generate the graded ideal, one can take three
normalized nonzero binomials. When fewer suffice, an equation may be repeated. -/
theorem exists_three_binomial_generators_of_span (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (g : Fin 3 → R K)
    (hg : Ideal.span (Set.range g) = Ideal.span (weightedBinomials K n)) :
    ∃ c : Fin 3 → R K, (∀ i, ∃ u v : Exponent, u ≠ v ∧
      c i = monomial u 1 - monomial v 1) ∧
      Ideal.span (Set.range c) = Ideal.span (weightedBinomials K n) := by
  obtain ⟨l, hl, b, hb, hbspan⟩ := exists_binomial_generators_le K n hn g hg
  let u₀ : Exponent := Finsupp.single 0 (n 1)
  let v₀ : Exponent := Finsupp.single 1 (n 0)
  let b₀ : R K := monomial u₀ 1 - monomial v₀ 1
  have hu₀ : u₀ ≠ v₀ := by
    intro he
    have h := congrArg (fun x : Exponent => x 0) he
    simp [u₀, v₀, (hn 1).ne'] at h
  have hb₀ : b₀ ∈ weightedBinomials K n := by
    refine ⟨u₀, v₀, ?_, rfl⟩
    simp [u₀, v₀, Finsupp.weight_single, Nat.mul_comm]
  have hb₀nz : b₀ ≠ 0 := by
    intro h
    have hc := congrArg (MvPolynomial.coeff u₀) h
    simp [b₀, MvPolynomial.coeff_monomial, Ne.symm hu₀] at hc
  let c (i : Fin 3) : R K := if hi : i.val < l then b ⟨i.val, hi⟩ else b₀
  have hc (i : Fin 3) : c i ∈ weightedBinomials K n ∧ c i ≠ 0 := by
    unfold c
    split
    · exact hb _
    · exact ⟨hb₀, hb₀nz⟩
  refine ⟨c, ?_, ?_⟩
  · intro i
    obtain ⟨⟨u, v, _, he⟩, hz⟩ := hc i
    exact ⟨u, v, fun huv => hz (by simp [he, huv]), he⟩
  · apply le_antisymm
    · exact Ideal.span_mono (Set.range_subset_iff.mpr fun i => (hc i).1)
    · rw [← hbspan]
      apply Ideal.span_mono
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨i.val, i.isLt.trans_le hl⟩, ?_⟩
      simp [c, i.isLt]

open E4.Classification.BinomialKernel in
/-- The archived regular presentation gives a presentation by three
normalized binomials over the same field. -/
theorem NumberedGenerators.isCompleteIntersection_of_archive
    {M : NumericalSemigroup} {n : Fin 4 → ℕ} (hnum : NumberedGenerators M n)
    (hn : ∀ i, 0 < n i) (hci : Cyclotomic.HasCompleteIntersectionPresentation (K := K) n) :
    M.IsCompleteIntersection K := by
  have hweight (u : Exponent) : exponentWeight n u = Finsupp.weight n u := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · simp [exponentWeight]
    · simp
  have hbinomials : toricBinomials K n = weightedBinomials K n := by
    ext f
    simp only [toricBinomials, weightedBinomials, Set.mem_setOf_eq, hweight]
  have hkernel : RingHom.ker (MvPolynomial.eval₂Hom Polynomial.C
      (fun i => (Polynomial.X : Polynomial K) ^ n i)) = Ideal.span (weightedBinomials K n) := by
    change RingHom.ker (toricParametrization K n) = _
    rw [toric_kernel_eq_span_binomials, hbinomials]
  obtain ⟨rs, hlen, hspan, _⟩ := hci
  have hlen' : rs.length = 3 := by
    simp only [Fintype.card_fin] at hlen
    omega
  let g (i : Fin 3) : R K := rs.get (i.cast hlen'.symm)
  have hrange : Set.range g = {f | f ∈ rs} := by
    ext f
    change (∃ i, g i = f) ↔ f ∈ rs
    rw [List.mem_iff_get]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.cast hlen'.symm, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.cast hlen', by simp [g]⟩
  have hg : Ideal.span (Set.range g) = Ideal.span (weightedBinomials K n) := by
    rw [hrange, ← hkernel]
    exact hspan
  obtain ⟨b, hb, hspan⟩ := exists_three_binomial_generators_of_span K n hn g hg
  exact hnum.isCompleteIntersection_of_numbered_binomials K b hb (hkernel.trans hspan.symm)

end
end CyclotomicE4
