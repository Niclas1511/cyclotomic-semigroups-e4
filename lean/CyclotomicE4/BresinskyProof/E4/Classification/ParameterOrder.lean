module

public import CyclotomicE4.BresinskyProof.E4.Classification.RectangularApery
public import CyclotomicE4.BresinskyProof.E4.Classification.SupportPattern

/-!
# Intrinsic triangular order in the common-parameter case

Actual symmetry and critical witnesses using coordinate zero imply that the
other three variables can be ordered so that each critical right-hand side
uses only the parameter and earlier variables.  No ordering is an input.
-/

@[expose] public section
namespace E4.Classification

open Cyclotomic Cyclotomic.Stretched

theorem parameter_dependencies_triangular (n : Fin 4 → ℕ)
    (hc : CofiniteGenerated n) (hgap : ∃ g, ¬ Generated n g)
    (hn : ∀ i, 0 < n i) (hsym : StandardSymmetric n hc)
    (hcover : CriticalParameterCover n 0) (w : Fin 4 → Fin 4 → ℕ)
    (hwself : ∀ i, w i i = 0)
    (hw : ∀ i, i ≠ 0 → weight n (w i) = criticalExponent n i * n i)
    (hwp : ∀ i, i ≠ 0 → 0 < w i 0) :
    ∃ e : Equiv.Perm (Fin 3),
      ∀ i j, 0 < w (e i).succ (e j).succ → j < i := by
  classical
  let dep : Fin 3 → Fin 3 → Bool := fun i j => decide (0 < w i.succ j.succ)
  have h0 : ∀ i, dep i i = false := by
    intro i
    simp [dep, hwself]
  have h2 : ∀ i j, i ≠ j → ¬ (dep i j = true ∧ dep j i = true) := by
    intro i j _ hij
    have hij' : 0 < w i.succ j.succ := of_decide_eq_true hij.1
    have hji' : 0 < w j.succ i.succ := of_decide_eq_true hij.2
    apply no_closed_incoming_critical_subset n hc hgap hn hsym 0 hcover
      {i.succ, j.succ} (by simp)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm⟩) w
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hw _ (Fin.succ_ne_zero _)
      · have heq := Finset.mem_singleton.mp ha
        subst a
        exact hw _ (Fin.succ_ne_zero _)
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hwp _ (Fin.succ_ne_zero _)
      · have heq := Finset.mem_singleton.mp ha
        subst a
        exact hwp _ (Fin.succ_ne_zero _)
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨j.succ, by simp, hji'⟩
      · have heq := Finset.mem_singleton.mp ha
        subst a
        exact ⟨i.succ, by simp, hij'⟩
  have h3 : ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      ¬ (dep i j = true ∧ dep j k = true ∧ dep k i = true) := by
    intro i j k _ _ _ hijk
    have hij : 0 < w i.succ j.succ := of_decide_eq_true hijk.1
    have hjk : 0 < w j.succ k.succ := of_decide_eq_true hijk.2.1
    have hki : 0 < w k.succ i.succ := of_decide_eq_true hijk.2.2
    apply no_closed_incoming_critical_subset n hc hgap hn hsym 0 hcover
      {i.succ, j.succ, k.succ} (by simp)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm,
          (Fin.succ_ne_zero k).symm⟩) w
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact hw _ (Fin.succ_ne_zero _)
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact hwp _ (Fin.succ_ne_zero _)
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨k.succ, by simp, hki⟩
      · exact ⟨i.succ, by simp, hij⟩
      · exact ⟨j.succ, by simp, hjk⟩
  obtain ⟨e, he⟩ := three_vertex_dependencies_triangular dep h0 h2 h3
  exact ⟨e, fun i j hij => he i j (decide_eq_true hij)⟩

end E4.Classification
