module

public import Mathlib

/-!
# Finite factorizations in a finitely generated submonoid of ℕ

All sets below are actual finite sets of exponent vectors, not abstract
cardinality parameters. No Euler-series or commutative-algebra facts are assumed.
-/

@[expose] public section
namespace Cyclotomic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (n : ι → ℕ) (u : ι → ℕ) : ℕ := ∑ i, u i * n i

def Generated (n : ι → ℕ) (d : ℕ) : Prop := ∃ u, weight n u = d

omit [DecidableEq ι] in
@[simp] theorem weight_zero (n : ι → ℕ) : weight n 0 = 0 := by
  simp [weight]

omit [DecidableEq ι] in
@[simp] theorem weight_add (n : ι → ℕ) (u v : ι → ℕ) :
    weight n (u + v) = weight n u + weight n v := by
  simp [weight, add_mul, Finset.sum_add_distrib]

@[simp] theorem weight_single (n : ι → ℕ) (i : ι) (k : ℕ) :
    weight n (Pi.single i k) = k * n i := by
  classical
  rw [weight, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

omit [DecidableEq ι] in
theorem generated_zero (n : ι → ℕ) : Generated n 0 := ⟨0, weight_zero n⟩

omit [DecidableEq ι] in
theorem generated_add {n : ι → ℕ} {a b : ℕ}
    (ha : Generated n a) (hb : Generated n b) : Generated n (a + b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, weight_add n u v⟩

theorem generated_mul_generator (n : ι → ℕ) (i : ι) (k : ℕ) :
    Generated n (k * n i) := ⟨Pi.single i k, weight_single n i k⟩

omit [DecidableEq ι] in
theorem exponent_le_weight (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (u : ι → ℕ) (i : ι) : u i ≤ weight n u := by
  calc
    u i ≤ u i * n i := Nat.le_mul_of_pos_right _ (hn i)
    _ ≤ ∑ j, u j * n j := Finset.single_le_sum (f := fun j => u j * n j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

def factorizations (n : ι → ℕ) (d : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun i => Finset.range (d / n i + 1)).filter fun u => weight n u = d

@[simp] theorem mem_factorizations (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (d : ℕ) (u : ι → ℕ) : u ∈ factorizations n d ↔ weight n u = d := by
  simp only [factorizations, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hu
    refine ⟨fun i => ?_, hu⟩
    have hmul : u i * n i ≤ d := by
      rw [← hu]
      exact Finset.single_le_sum (f := fun j => u j * n j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have := (Nat.le_div_iff_mul_le (hn i)).mpr hmul
    omega


end Cyclotomic
