module

public import CyclotomicE4.BresinskyProof.E4.Classification.Critical

/-!
# Actual semigroup membership forced by one pure critical relation

The relation may be one-sided: the exponent on the second generator is
not assumed critical. A finite residue-class argument produces a positive
Frobenius complement for a two-generator gap. Intrinsic critical
minimality then proves the exact intersection with the pair-gcd multiples.
No symmetry or presentation-ideal hypothesis is used.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic

/-- Genuine two-generator semigroup membership as a nonnegative expression. -/
theorem generated_pair_iff (a b x : ℕ) :
    Generated ![a, b] x ↔ ∃ s t : ℕ, x = s * a + t * b := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u 0, u 1, by simpa [weight, Fin.sum_univ_two] using hu.symm⟩
  · rintro ⟨s, t, hx⟩
    exact ⟨![s, t], by simpa [weight, Fin.sum_univ_two] using hx.symm⟩

/-- Multiplication by a number prime to b permutes all b residue classes. -/
theorem coprime_residue_representative (a b x : ℕ) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    ∃ r : ℕ, r < b ∧ (r * a) % b = x % b := by
  let f : Fin b → Fin b := fun r => ⟨(r.val * a) % b, Nat.mod_lt _ hb⟩
  have hinj : Function.Injective f := by
    intro r s hrs
    have hmod : r.val * a ≡ s.val * a [MOD b] := congrArg Fin.val hrs
    have heq := (hmod.cancel_right_of_coprime hcop.symm).eq_of_lt_of_lt r.isLt s.isLt
    exact Fin.ext heq
  have hsurj : Function.Surjective f := (Finite.injective_iff_surjective).mp hinj
  obtain ⟨r, hr⟩ := hsurj ⟨x % b, Nat.mod_lt _ hb⟩
  exact ⟨r.val, r.isLt, congrArg Fin.val hr⟩

/-- Every gap in a coprime two-generator semigroup has a complement to ab
using strictly positive coefficients of BOTH generators. This includes
all boundary cases without assuming a,b are greater than one. -/
theorem pair_gap_positive_complement (a b x : ℕ) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hgap : ¬ Generated ![a, b] x) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ a * b = x + s * a + t * b := by
  obtain ⟨r, hrb, hrmod⟩ := coprime_residue_representative a b x hb hcop
  have hmod : r * a ≡ x [MOD b] := hrmod
  have hlt : x < r * a := by
    by_contra hnot
    have hle : r * a ≤ x := by omega
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    apply hgap
    apply (generated_pair_iff a b x).mpr
    refine ⟨r, q, ?_⟩
    have hsub := Nat.sub_add_cancel hle
    rw [hq] at hsub
    nlinarith only [hsub]
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hmod.symm
  have htrel : x + t * b = r * a := by
    have hsub := Nat.sub_add_cancel hlt.le
    rw [ht] at hsub
    nlinarith only [hsub]
  have htpos : 0 < t := by
    by_contra ht0
    have hz : t = 0 := by omega
    rw [hz, zero_mul, add_zero] at htrel
    omega
  refine ⟨b - r, t, by omega, htpos, ?_⟩
  have hsub : b - r + r = b := Nat.sub_add_cancel hrb.le
  nlinarith only [htrel, congrArg (fun z => z * a) hsub]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Exact actual-semigroup membership on multiples of the pair gcd.
Even an arbitrary factorization of g*x, involving other generators,
forces x into the normalized two-generator semigroup. -/
theorem pure_critical_pair_gcd_membership (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) (x : ℕ) :
    Generated n (Nat.gcd (n i) (n j) * x) ↔
      Generated ![k, criticalExponent n i] x := by
  let g := Nat.gcd (n i) (n j)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (n j) (hn i)
  have hnorm := critical_pure_relation_normalization n hn hij k hrel
  have hni : n i = k * g := hnorm.1
  have hnj : n j = criticalExponent n i * g := hnorm.2
  constructor
  · rintro ⟨u, hu⟩
    change weight n u = g * x at hu
    by_contra hgap
    obtain ⟨s, t, hs, _ht, hcomp⟩ := pair_gap_positive_complement k (criticalExponent n i) x
      (criticalExponent_pos n hn i) (critical_pure_relation_coprime n hn hij k hrel).symm hgap
    let w := u + Pi.single i s + Pi.single j t
    have hw : weight n w = criticalExponent n i * n i := by
      rw [weight_add, weight_add, weight_single, weight_single, hu, hni, hnj]
      calc
        g * x + s * (k * g) + t * (criticalExponent n i * g) =
            (x + s * k + t * criticalExponent n i) * g := by ring
        _ = (k * criticalExponent n i) * g := by rw [hcomp]
        _ = criticalExponent n i * (k * g) := by ring
    have hwi : 0 < w i := by
      change 0 < u i + (Pi.single i s : ι → ℕ) i + (Pi.single j t : ι → ℕ) i
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij]
      omega
    have hpure := pure_factorization_unique_of_le n hn hw le_rfl (Or.inr hwi)
    have hupure : u = Pi.single i (u i) := by
      funext l
      by_cases hli : l = i
      · subst l
        simp
      · have hzero := congrFun hpure l
        change u l + (Pi.single i s : ι → ℕ) l +
          (Pi.single j t : ι → ℕ) l = (Pi.single i (criticalExponent n i) : ι → ℕ) l at hzero
        simp only [Pi.single_eq_of_ne hli] at hzero
        have hul : u l = 0 := by omega
        simp [Pi.single_eq_of_ne hli, hul]
    have hux : x = u i * k := by
      have hpw := congrArg (weight n) hupure
      rw [hu, weight_single, hni] at hpw
      apply Nat.eq_of_mul_eq_mul_left hg
      nlinarith only [hpw]
    apply hgap
    apply (generated_pair_iff k (criticalExponent n i) x).mpr
    exact ⟨u i, 0, by simpa using hux⟩
  · intro hx
    obtain ⟨s, t, hx⟩ := (generated_pair_iff k (criticalExponent n i) x).mp hx
    refine ⟨Pi.single i s + Pi.single j t, ?_⟩
    change weight n (Pi.single i s + Pi.single j t) = g * x
    rw [weight_add, weight_single, weight_single, hni, hnj, hx]
    ring

/-- Every actual generator, including every additional generator, belongs
to the normalized two-generator semigroup. No symmetry assumption occurs. -/
theorem pure_critical_pair_generator_membership (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) (h : ι) :
    Generated ![k, criticalExponent n i] (n h) := by
  apply (pure_critical_pair_gcd_membership n hn hij k hrel (n h)).mp
  exact generated_mul_generator n h (Nat.gcd (n i) (n j))

/-- An explicit nonnegative pair expression, suitable for constructing
concrete gluing data from the actual critical pair. -/
theorem pure_critical_pair_generator_expression (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) (h : ι) :
    ∃ s t : ℕ, n h = s * k + t * criticalExponent n i :=
  (generated_pair_iff k (criticalExponent n i) (n h)).mp
    (pure_critical_pair_generator_membership n hn hij k hrel h)

end E4.Classification
