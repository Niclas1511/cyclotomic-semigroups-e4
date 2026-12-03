module

public import CyclotomicE4.BresinskyProof.E4.Classification.PurePairMembership
public import CyclotomicE4.BresinskyProof.E4.Classification.Symmetry

/-! # Intrinsic coefficients for the normalized three-generator block -/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

theorem common_divisor_eq_one_of_cofinite {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (hc : CofiniteGenerated n) (a : ℕ)
    (ha : ∀ i, a ∣ n i) : a = 1 := by
  have hgenerated : ∀ x, Generated n x → a ∣ x := by
    rintro x ⟨u, rfl⟩
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (ha i) (u i)
  let F := actualFrobenius n hc
  have h1 : a ∣ F + 1 := hgenerated _ (generated_of_actualFrobenius_lt n hc (by omega))
  have h2 : a ∣ F + 2 := hgenerated _ (generated_of_actualFrobenius_lt n hc (by omega))
  have hone : a ∣ 1 := by
    have h := Nat.dvd_sub h2 h1
    simpa using h
  exact Nat.dvd_one.mp hone

/-- A critical third row supported in the pure-pair block has precisely
the expected gcd quotient exponent. The coefficient is not an input. -/
theorem critical_third_eq_gcd_quotient (n : Fin 4 → ℕ)
    (hn : ∀ i, 0 < n i)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (s t : ℕ) (hrow : criticalExponent n 2 * n 2 = s * n 0 + t * n 1) :
    criticalExponent n 2 =
      Nat.gcd (n 0) (n 1) / Nat.gcd (Nat.gcd (n 0) (n 1)) (n 2) := by
  let g := Nat.gcd (n 0) (n 1)
  let q := Nat.gcd g (n 2)
  let a := g / q
  let b := n 2 / q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (n 1) (hn 0)
  have hq : 0 < q := Nat.gcd_pos_of_pos_left (n 2) hg
  have hqg : q ∣ g := Nat.gcd_dvd_left _ _
  have hqn : q ∣ n 2 := Nat.gcd_dvd_right _ _
  have hga : a * q = g := Nat.div_mul_cancel hqg
  have hnb : b * q = n 2 := Nat.div_mul_cancel hqn
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hg hqg) hq
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hq
  have hgn : g ∣ criticalExponent n 2 * n 2 := by
    rw [hrow]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) s)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) t)
  obtain ⟨r, hr⟩ := hgn
  have hab : a ∣ criticalExponent n 2 * b := by
    refine ⟨r, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hq
    nlinarith only [hr, hga, hnb]
  have hadvd : a ∣ criticalExponent n 2 := hcop.dvd_of_dvd_mul_right hab
  have hle : a ≤ criticalExponent n 2 := Nat.le_of_dvd (criticalExponent_pos n hn 2) hadvd
  have hcross : g * b = a * n 2 := by nlinarith only [hga, hnb]
  have hmem : Generated ![criticalExponent n 1, criticalExponent n 0] b := by
    apply (pure_critical_pair_gcd_membership n hn (show (0 : Fin 4) ≠ 1 by decide)
      (criticalExponent n 1) hpair b).mp
    change Generated n (g * b)
    rw [hcross]
    exact generated_mul_generator n 2 a
  obtain ⟨u, v, huv⟩ :=
    (generated_pair_iff (criticalExponent n 1) (criticalExponent n 0) b).mp hmem
  have hnorm := critical_pure_relation_normalization n hn
    (show (0 : Fin 4) ≠ 1 by decide) (criticalExponent n 1) hpair
  have htrial : CriticalMultiple n 2 a := by
    refine ⟨ha, ![u, v, 0, 0], by simp, ?_⟩
    simp only [weight, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, add_zero]
    have hn0 : n 0 = criticalExponent n 1 * g := hnorm.1
    have hn1 : n 1 = criticalExponent n 0 * g := hnorm.2
    rw [hn0, hn1]
    nlinarith only [huv, hcross]
  have hge : criticalExponent n 2 ≤ a := criticalExponent_le htrial
  exact Nat.le_antisymm hge hle

theorem normalized_pair_parameters (n : Fin 4 → ℕ) (hn : ∀ i, 0 < n i)
    (hpair : criticalExponent n 0 * n 0 = criticalExponent n 1 * n 1)
    (s t : ℕ) (hrow : criticalExponent n 2 * n 2 = s * n 0 + t * n 1) :
    let q := Nat.gcd (Nat.gcd (n 0) (n 1)) (n 2)
    n 0 / q = criticalExponent n 1 * criticalExponent n 2 ∧
      n 1 / q = criticalExponent n 0 * criticalExponent n 2 := by
  dsimp
  let g := Nat.gcd (n 0) (n 1)
  let q := Nat.gcd g (n 2)
  have hnorm := critical_pure_relation_normalization n hn
    (show (0 : Fin 4) ≠ 1 by decide) (criticalExponent n 1) hpair
  have hc := critical_third_eq_gcd_quotient n hn hpair s t hrow
  constructor
  · calc
      n 0 / q = (criticalExponent n 1 * g) / q := congrArg (fun x => x / q) hnorm.1
      _ = criticalExponent n 1 * (g / q) := Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)
      _ = criticalExponent n 1 * criticalExponent n 2 := congrArg (_ * ·) hc.symm
  · calc
      n 1 / q = (criticalExponent n 0 * g) / q := congrArg (fun x => x / q) hnorm.2
      _ = criticalExponent n 0 * (g / q) := Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)
      _ = criticalExponent n 0 * criticalExponent n 2 := congrArg (_ * ·) hc.symm

theorem third_block_gcd_coprime_of_cofinite (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) :
    Nat.Coprime (Nat.gcd (Nat.gcd (n 0) (n 1)) (n 2)) (n 3) := by
  let q := Nat.gcd (Nat.gcd (n 0) (n 1)) (n 2)
  change Nat.gcd q (n 3) = 1
  apply common_divisor_eq_one_of_cofinite n hc
  intro i
  fin_cases i
  · exact dvd_trans (Nat.gcd_dvd_left q (n 3))
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  · exact dvd_trans (Nat.gcd_dvd_left q (n 3))
      (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  · exact dvd_trans (Nat.gcd_dvd_left q (n 3)) (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

end E4.Classification
