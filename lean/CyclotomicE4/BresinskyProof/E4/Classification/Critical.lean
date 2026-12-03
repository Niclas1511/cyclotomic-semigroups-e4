module

public import CyclotomicE4.BresinskyProof.Cyclotomic.RemainingGoals

/-!
# Intrinsic critical multiples for an actual finitely generated numerical monoid

No Bresinsky presentation, Markov basis, symmetry or CI assumption occurs in
this file.  The minimum is formed from actual exponent-vector equalities.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive pure i-multiple represented without using generator i. -/
def CriticalMultiple (n : ι → ℕ) (i : ι) (c : ℕ) : Prop :=
  0 < c ∧ ∃ u : ι → ℕ, u i = 0 ∧ weight n u = c * n i

/-- The least actual critical coefficient; existence/positivity are proved
under the explicit positivity and at-least-two-generators hypotheses below. -/
noncomputable def criticalExponent (n : ι → ℕ) (i : ι) : ℕ :=
  sInf {c : ℕ | CriticalMultiple n i c}

/-- One other positive generator already supplies a critical multiple. -/
theorem criticalMultiple_exists [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (i : ι) : ∃ c, CriticalMultiple n i c := by
  obtain ⟨j, hji⟩ := exists_ne i
  refine ⟨n j, hn j, Pi.single j (n i), ?_, ?_⟩
  · simp [Pi.single_eq_of_ne hji.symm]
  · rw [weight_single]
    exact Nat.mul_comm _ _

/-- The minimum belongs to the actual set, rather than an abstract bound. -/
theorem criticalExponent_spec [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (i : ι) :
    CriticalMultiple n i (criticalExponent n i) :=
  Nat.sInf_mem (criticalMultiple_exists n hn i)

theorem criticalExponent_pos [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (i : ι) : 0 < criticalExponent n i :=
  (criticalExponent_spec n hn i).1

theorem criticalExponent_witness [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (i : ι) :
    ∃ u : ι → ℕ, u i = 0 ∧ weight n u = criticalExponent n i * n i :=
  (criticalExponent_spec n hn i).2

/-- A selected actual witness for each intrinsic critical exponent. -/
noncomputable def criticalWitness [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (i : ι) : ι → ℕ :=
  Classical.choose (criticalExponent_witness n hn i)

@[simp] theorem criticalWitness_self [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (i : ι) : criticalWitness n hn i i = 0 :=
  (Classical.choose_spec (criticalExponent_witness n hn i)).1

theorem criticalWitness_weight [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (i : ι) :
    weight n (criticalWitness n hn i) = criticalExponent n i * n i :=
  (Classical.choose_spec (criticalExponent_witness n hn i)).2

omit [DecidableEq ι] in
/-- Intrinsic minimality does not require a chosen ideal presentation. -/
theorem criticalExponent_le {n : ι → ℕ} {i : ι} {c : ℕ}
    (hc : CriticalMultiple n i c) : criticalExponent n i ≤ c :=
  Nat.sInf_le hc

omit [DecidableEq ι] in
theorem not_criticalMultiple_below {n : ι → ℕ} {i : ι} {c : ℕ}
    (hc : c < criticalExponent n i) : ¬ CriticalMultiple n i c := by
  intro h
  exact Nat.not_le_of_gt hc (criticalExponent_le h)

theorem criticalExponent_le_other_generator (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) {i j : ι} (hji : j ≠ i) :
    criticalExponent n i ≤ n j := by
  apply criticalExponent_le
  refine ⟨hn j, Pi.single j (n i), ?_, ?_⟩
  · simp [Pi.single_eq_of_ne hji.symm]
  · rw [weight_single]
    exact Nat.mul_comm _ _

/-- Minimality of the given generators makes every critical coefficient at least two. -/
theorem two_le_criticalExponent [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hminimal : MinimalGenerators n) (i : ι) :
    2 ≤ criticalExponent n i := by
  have hp := criticalExponent_pos n hn i
  obtain ⟨u, hui, huw⟩ := criticalExponent_witness n hn i
  by_contra h
  have heq : criticalExponent n i = 1 := by omega
  exact hminimal i ⟨u, hui, by simpa [heq] using huw⟩

/-- Delete one coordinate of a factorization. -/
def eraseCoordinate (u : ι → ℕ) (i : ι) : ι → ℕ :=
  fun j => if j = i then 0 else u j

omit [Fintype ι] in
@[simp] theorem eraseCoordinate_self (u : ι → ℕ) (i : ι) :
    eraseCoordinate u i i = 0 := by simp [eraseCoordinate]

omit [Fintype ι] in
@[simp] theorem eraseCoordinate_ne (u : ι → ℕ) {i j : ι} (hji : j ≠ i) :
    eraseCoordinate u i j = u j := by simp [eraseCoordinate, hji]

omit [Fintype ι] in
theorem single_add_eraseCoordinate (u : ι → ℕ) (i : ι) :
    Pi.single i (u i) + eraseCoordinate u i = u := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [eraseCoordinate]
  · simp [eraseCoordinate, hji]

theorem weight_decomposition (n u : ι → ℕ) (i : ι) :
    weight n u = u i * n i + weight n (eraseCoordinate u i) := by
  have h := congrArg (weight n) (single_add_eraseCoordinate u i)
  simpa only [weight_add, weight_single] using h.symm

omit [DecidableEq ι] in
theorem weight_eq_zero_iff (n : ι → ℕ) (hn : ∀ i, 0 < n i) (u : ι → ℕ) :
    weight n u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have hi := exponent_le_weight n hn u i
    simp only [h, Pi.zero_apply] at hi ⊢
    omega
  · rintro rfl
    exact weight_zero n

omit [DecidableEq ι] in
theorem coordinate_mul_le_weight (n u : ι → ℕ) (i : ι) :
    u i * n i ≤ weight n u := by
  exact Finset.single_le_sum (f := fun j => u j * n j)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

omit [DecidableEq ι] in
theorem coordinate_le_of_pure_weight (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    {u : ι → ℕ} {i : ι} {k : ℕ} (hw : weight n u = k * n i) : u i ≤ k := by
  have h := coordinate_mul_le_weight n u i
  rw [hw] at h
  exact Nat.le_of_mul_le_mul_right h (hn i)

theorem eq_single_of_coordinate_eq (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    {u : ι → ℕ} {i : ι} {k : ℕ}
    (hw : weight n u = k * n i) (hui : u i = k) : u = Pi.single i k := by
  have hd := weight_decomposition n u i
  rw [hw, hui] at hd
  have hz : weight n (eraseCoordinate u i) = 0 := by omega
  have he := (weight_eq_zero_iff n hn (eraseCoordinate u i)).mp hz
  have h := single_add_eraseCoordinate u i
  simpa [he, hui] using h.symm

/-- Below the intrinsic critical coefficient there is exactly one pure-weight
factorization. At the critical coefficient the same conclusion holds for
any factorization still using variable i. -/
theorem pure_factorization_unique_of_le
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    {u : ι → ℕ} {i : ι} {k : ℕ}
    (hw : weight n u = k * n i) (hk : k ≤ criticalExponent n i)
    (hstrict : k < criticalExponent n i ∨ 0 < u i) :
    u = Pi.single i k := by
  have hui := coordinate_le_of_pure_weight n hn hw
  by_cases heq : u i = k
  · exact eq_single_of_coordinate_eq n hn hw heq
  have hlt : u i < k := by omega
  have hcpos : 0 < k - u i := by omega
  have hcsmall : k - u i < criticalExponent n i := by
    rcases hstrict with hs | hs <;> omega
  have hd := weight_decomposition n u i
  rw [hw] at hd
  have hrest : weight n (eraseCoordinate u i) = (k - u i) * n i := by
    rw [Nat.sub_mul]
    omega
  exact False.elim ((not_criticalMultiple_below hcsmall)
    ⟨hcpos, eraseCoordinate u i, eraseCoordinate_self u i, hrest⟩)

theorem pure_factorization_unique (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    {u : ι → ℕ} {i : ι} {k : ℕ}
    (hw : weight n u = k * n i) (hk : k < criticalExponent n i) :
    u = Pi.single i k :=
  pure_factorization_unique_of_le n hn hw hk.le (Or.inl hk)

/-- Actual full fiber, not a hypothetical Markov component. -/
theorem factorizations_subcritical_pure (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (i : ι) (k : ℕ) (hk : k < criticalExponent n i) :
    factorizations n (k * n i) = {Pi.single i k} := by
  ext u
  rw [mem_factorizations n hn, Finset.mem_singleton]
  constructor
  · intro hw
    exact pure_factorization_unique n hn hw hk
  · rintro rfl
    exact weight_single n i k

/-- Every nonpure critical factorization omits the critical variable. -/
theorem critical_factorization_dichotomy (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    {u : ι → ℕ} {i : ι} (hw : weight n u = criticalExponent n i * n i) :
    u = Pi.single i (criticalExponent n i) ∨ u i = 0 := by
  by_cases hui : u i = 0
  · exact Or.inr hui
  · exact Or.inl (pure_factorization_unique_of_le n hn hw le_rfl (Or.inr (by omega)))

omit [DecidableEq ι] in
/-- Concrete upper bound on every exponent in an actual critical witness. -/
theorem critical_witness_coordinate_bound (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    {u : ι → ℕ} {i : ι} (hw : weight n u = criticalExponent n i * n i) (j : ι) :
    u j ≤ (criticalExponent n i * n i) / n j := by
  apply (Nat.le_div_iff_mul_le (hn j)).mpr
  simpa only [hw] using coordinate_mul_le_weight n u j

/-- Endpoint supports are disjoint for every actual critical relation. -/
theorem critical_witness_disjoint (n : ι → ℕ) {u : ι → ℕ} {i : ι}
    (hui : u i = 0) :
    ∀ j, (Pi.single i (criticalExponent n i) : ι → ℕ) j = 0 ∨ u j = 0 := by
  intro j
  by_cases hji : j = i
  · subst j
    exact Or.inr hui
  · exact Or.inl (by simp [Pi.single_eq_of_ne hji])

/-- Every positive member of a nonredundant generating family with at least
 two elements is at least two; this supplies an actual gap at one. -/
theorem two_le_generator [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hminimal : MinimalGenerators n) (i : ι) : 2 ≤ n i := by
  obtain ⟨j, hji⟩ := exists_ne i
  exact (two_le_criticalExponent n hn hminimal j).trans
    (criticalExponent_le_other_generator n hn hji.symm)

theorem one_not_generated [Nontrivial ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hminimal : MinimalGenerators n) : ¬ Generated n 1 := by
  rintro ⟨u, hu⟩
  have hzero : u = 0 := by
    funext i
    change u i = 0
    have hbound : u i * n i ≤ 1 := by simpa only [hu] using coordinate_mul_le_weight n u i
    have hni := two_le_generator n hn hminimal i
    by_contra hne
    have hui : 1 ≤ u i := by omega
    have htwo : 2 ≤ u i * n i := by
      calc
        2 = 1 * 2 := by norm_num
        _ ≤ u i * n i := Nat.mul_le_mul hui hni
    omega
  simp [hzero] at hu

omit [Fintype ι] in
/-- Remove an available pure monomial, with an exact vector identity. -/
theorem single_add_sub_eq (u : ι → ℕ) (i : ι) (k : ℕ) (hk : k ≤ u i) :
    Pi.single i k + (u - Pi.single i k) = u := by
  funext j
  by_cases hji : j = i
  · subst j
    simpa using Nat.add_sub_of_le hk
  · simp [Pi.single_eq_of_ne hji]

/-- Mutual occurrence in critical witnesses forces the degenerate pure pair.
This is the intrinsic inequality behind later critical-binomial support bounds. -/
theorem reciprocal_critical_witnesses_force_pure_pair
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j)
    (u v : ι → ℕ)
    (hui : u i = 0) (huw : weight n u = criticalExponent n i * n i)
    (hvw : weight n v = criticalExponent n j * n j)
    (huj : criticalExponent n j ≤ u j) (hvi : 0 < v i) :
    u = Pi.single j (criticalExponent n j) ∧
      v = Pi.single i (criticalExponent n i) := by
  let r : ι → ℕ := u - Pi.single j (criticalExponent n j)
  have hdecomp : Pi.single j (criticalExponent n j) + r = u :=
    single_add_sub_eq u j _ huj
  have hri : r i = 0 := by
    simp [r, hui, Pi.single_eq_of_ne hij]
  have hweight : weight n (r + v) = criticalExponent n i * n i := by
    have hd := congrArg (weight n) hdecomp
    rw [weight_add, weight_single, huw] at hd
    rw [weight_add, hvw]
    omega
  have hwpos : 0 < (r + v) i := by simpa only [Pi.add_apply, hri, zero_add] using hvi
  have hpure : r + v = Pi.single i (criticalExponent n i) :=
    pure_factorization_unique_of_le n hn hweight le_rfl (Or.inr hwpos)
  have hrzero : r = 0 := by
    funext k
    by_cases hki : k = i
    · subst k
      exact hri
    · have h := congrFun hpure k
      simp only [Pi.add_apply, Pi.single_eq_of_ne hki] at h
      change r k = 0
      omega
  constructor
  · simpa [hrzero] using hdecomp.symm
  · simpa [hrzero] using hpure

/-- A nonpure critical witness has a strict bound in a coordinate whose
critical witness uses the original variable. -/
theorem critical_witness_lt_of_reciprocal_nonpure
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j)
    (u v : ι → ℕ)
    (hui : u i = 0) (huw : weight n u = criticalExponent n i * n i)
    (hvw : weight n v = criticalExponent n j * n j)
    (hvi : 0 < v i) (hnonpure : u ≠ Pi.single j (criticalExponent n j)) :
    u j < criticalExponent n j := by
  by_contra h
  have hge : criticalExponent n j ≤ u j := by omega
  exact hnonpure (reciprocal_critical_witnesses_force_pure_pair
    n hn hij u v hui huw hvw hge hvi).1

/-- In particular the same strict bound follows from absence of a critical
pure-pair degree equality. -/
theorem critical_witness_lt_of_no_pure_pair
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j)
    (u v : ι → ℕ)
    (hui : u i = 0) (huw : weight n u = criticalExponent n i * n i)
    (hvw : weight n v = criticalExponent n j * n j)
    (hvi : 0 < v i)
    (hno : criticalExponent n i * n i ≠ criticalExponent n j * n j) :
    u j < criticalExponent n j := by
  apply critical_witness_lt_of_reciprocal_nonpure n hn hij u v hui huw hvw hvi
  intro hpure
  apply hno
  calc
    criticalExponent n i * n i = weight n u := huw.symm
    _ = criticalExponent n j * n j := by rw [hpure, weight_single]

/-- Any actual critical relation to one other pure power has primitive
coprime coefficients, independently of whether that other power is critical. -/
theorem critical_pure_relation_coprime [Nontrivial ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) :
    Nat.Coprime (criticalExponent n i) k := by
  let c := criticalExponent n i
  let g := Nat.gcd c k
  have hcpos : 0 < c := criticalExponent_pos n hn i
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left k hcpos
  change g = 1
  by_contra hne
  have hgbig : 1 < g := by omega
  have hp : 0 < c / g := Nat.div_pos (Nat.gcd_le_left k hcpos) hgpos
  have hpless : c / g < c := Nat.div_lt_self hcpos hgbig
  have hcg : c / g * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c k)
  have hkg : k / g * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_right c k)
  have hcancel : c / g * n i = k / g * n j := by
    apply Nat.eq_of_mul_eq_mul_right hgpos
    calc
      (c / g * n i) * g = (c / g * g) * n i := by ring
      _ = c * n i := by rw [hcg]
      _ = k * n j := hrel
      _ = (k / g * g) * n j := by rw [hkg]
      _ = (k / g * n j) * g := by ring
  have hcritical : CriticalMultiple n i (c / g) := by
    refine ⟨hp, Pi.single j (k / g), ?_, ?_⟩
    · simp [Pi.single_eq_of_ne hij]
    · rw [weight_single]
      exact hcancel.symm
  have hle : c ≤ c / g := criticalExponent_le hcritical
  omega

/-- Primitive pure critical relations imply the usual cross divisibilities. -/
theorem critical_pure_relation_dvd [Nontrivial ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) :
    criticalExponent n i ∣ n j ∧ k ∣ n i := by
  have hcop := critical_pure_relation_coprime n hn hij k hrel
  constructor
  · exact hcop.dvd_of_dvd_mul_left ⟨n i, hrel.symm⟩
  · exact hcop.symm.dvd_of_dvd_mul_left ⟨n j, hrel⟩

/-- The actual two-generator gcd normalization supplied by any pure critical
relation. This is the numerical input used in the principal-class cases. -/
theorem critical_pure_relation_normalization [Nontrivial ι]
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j) (k : ℕ)
    (hrel : criticalExponent n i * n i = k * n j) :
    n i = k * Nat.gcd (n i) (n j) ∧
      n j = criticalExponent n i * Nat.gcd (n i) (n j) := by
  have hcop := critical_pure_relation_coprime n hn hij k hrel
  have hdvd := (critical_pure_relation_dvd n hn hij k hrel).1
  obtain ⟨d, hd⟩ := hdvd
  have hni : n i = k * d := by
    apply Nat.eq_of_mul_eq_mul_left (criticalExponent_pos n hn i)
    calc
      criticalExponent n i * n i = k * n j := hrel
      _ = criticalExponent n i * (k * d) := by rw [hd]; ring
  have hg : Nat.gcd (n i) (n j) = d := by
    rw [hni, hd, Nat.gcd_mul_right, hcop.symm.gcd_eq_one, one_mul]
  exact ⟨by simpa only [hg] using hni, by simpa only [hg] using hd⟩

end E4.Classification
