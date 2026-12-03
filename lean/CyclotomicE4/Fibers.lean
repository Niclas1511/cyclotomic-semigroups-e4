import CyclotomicE4.PaperSetup
import Mathlib.Tactic

/-!
# The first six degrees of the Bresinsky presentation

This file formalizes the fiber statements of Lemmas 2.1–2.4 and
Corollary 2.6 under the Markov connectivity hypothesis.
-/

namespace CyclotomicE4
namespace BresinskyData

variable (p : BresinskyData)

private def moveTerm (i : Fin 5) (leftSide : Bool) : Fin 4 → ℕ :=
  if leftSide then p.left i else p.right i

set_option maxHeartbeats 5000000 in
/-- The ten terms of the five binomials form an antichain for divisibility. -/
private theorem moveTerm_le {i j : Fin 5} {s t : Bool}
    (h : p.moveTerm i s ≤ p.moveTerm j t) : i = j ∧ s = t := by
  have ha0 := p.a_pos 0
  have ha1 := p.a_pos 1
  have ha2 := p.a_pos 2
  have ha3 := p.a_pos 3
  have hb0 := p.b_pos 0
  have hb1 := p.b_pos 1
  have hb2 := p.b_pos 2
  have hb3 := p.b_pos 3
  cases s <;> cases t <;> fin_cases i <;> fin_cases j
  all_goals
    first
    | exact ⟨rfl, rfl⟩
    | exfalso
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp [moveTerm, leftExponents, rightExponents] at h0 h1 h2 h3
      omega

private theorem add_eq_moveTerm {i j : Fin 5} {s t : Bool} {w : Fin 4 → ℕ}
    (h : w + p.moveTerm i s = p.moveTerm j t) : w = 0 ∧ i = j ∧ s = t := by
  have hle : p.moveTerm i s ≤ p.moveTerm j t := by
    intro k
    have hk := congrFun h k
    simp only [Pi.add_apply] at hk
    change p.moveTerm i s k ≤ p.moveTerm j t k
    rw [← hk]
    exact Nat.le_add_left _ _
  obtain ⟨rfl, rfl⟩ := p.moveTerm_le hle
  refine ⟨?_, rfl, rfl⟩
  funext k
  have hk := congrFun h k
  simp only [Pi.add_apply, Pi.zero_apply] at hk ⊢
  omega

private theorem adj_iff_move {u v : Fin 4 → ℕ} :
    p.Adj u v ↔ ∃ (i : Fin 5) (w : Fin 4 → ℕ) (s : Bool),
      u = w + p.moveTerm i s ∧ v = w + p.moveTerm i (!s) := by
  constructor
  · rintro ⟨i, w, h | h⟩
    · exact ⟨i, w, true, h⟩
    · exact ⟨i, w, false, h⟩
  · rintro ⟨i, w, s, h⟩
    cases s
    · exact ⟨i, w, Or.inr h⟩
    · exact ⟨i, w, Or.inl h⟩

/-- The two terms of each Bresinsky relation are relatively prime. -/
theorem left_right_disjoint (i : Fin 5) (k : Fin 4) :
    p.left i k = 0 ∨ p.right i k = 0 := by
  fin_cases i <;> fin_cases k <;> simp [leftExponents, rightExponents]

theorem left_ne_right (i : Fin 5) : p.left i ≠ p.right i := by
  intro h
  have hle : p.moveTerm i true ≤ p.moveTerm i false := h.le
  have := (p.moveTerm_le hle).2
  contradiction

private theorem adj_closed_pair (i : Fin 5) {u v : Fin 4 → ℕ}
    (hu : u ∈ ({p.left i, p.right i} : Set _)) (hadj : p.Adj u v) :
    v ∈ ({p.left i, p.right i} : Set _) := by
  have hside : ∃ b, u = p.moveTerm i b := by
    rcases Set.mem_insert_iff.mp hu with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, Set.mem_singleton_iff.mp h⟩
  obtain ⟨b, rfl⟩ := hside
  obtain ⟨j, w, s, hfirst, hsecond⟩ := p.adj_iff_move.mp hadj
  obtain ⟨rfl, rfl, rfl⟩ := p.add_eq_moveTerm hfirst.symm
  cases s <;> simp [moveTerm] at hsecond <;> simp [hsecond]

/-- Lemma 2.1: the fiber at each relation degree consists of its two terms. -/
theorem relation_fiber (hm : p.Markov) (i : Fin 5) :
    fiber p.n (p.degree i) = {p.left i, p.right i} := by
  ext u
  change weightedDegree p.n u = p.degree i ↔ _
  constructor
  · intro h
    have hpath : Relation.ReflTransGen p.Adj (p.left i) u := hm h.symm
    clear h
    induction hpath with
    | refl => simp
    | tail _ hadj ih => exact p.adj_closed_pair i ih hadj
  · intro hu
    rcases Set.mem_insert_iff.mp hu with h | h
    · simp [h, degree]
    · rw [Set.mem_singleton_iff] at h
      rw [h, degree, ← p.homogeneous i]

/-- Lemma 2.1: the relation degrees are pairwise distinct. -/
theorem degree_injective (hm : p.Markov) : Function.Injective p.degree := by
  intro i j hij
  have hmemb : p.left j ∈ fiber p.n (p.degree i) := hij.symm
  rw [p.relation_fiber hm i] at hmemb
  rcases Set.mem_insert_iff.mp hmemb with h | h
  · have hle : p.moveTerm j true ≤ p.moveTerm i true := h.le
    exact (p.moveTerm_le hle).1.symm
  · rw [Set.mem_singleton_iff] at h
    have hle : p.moveTerm j true ≤ p.moveTerm i false := h.le
    exact (p.moveTerm_le hle).1.symm

/-- A factorization of a difference translates the fiber of the smaller degree
into the fiber of the larger degree. -/
private theorem translate_mem_fiber {d m : ℕ} {w u : Fin 4 → ℕ}
    (hle : d ≤ m) (hw : w ∈ fiber p.n (m - d)) (hu : u ∈ fiber p.n d) :
    w + u ∈ fiber p.n m := by
  change weightedDegree p.n w = m - d at hw
  change weightedDegree p.n u = d at hu
  change weightedDegree p.n (w + u) = m
  rw [weightedDegree_add, hw, hu, Nat.sub_add_cancel hle]

private theorem translate_relation_terms_mem_fiber {m : ℕ} {w : Fin 4 → ℕ} (i : Fin 5)
    (hle : p.degree i ≤ m) (hw : w ∈ fiber p.n (m - p.degree i)) :
    w + p.left i ∈ fiber p.n m ∧ w + p.right i ∈ fiber p.n m :=
  ⟨p.translate_mem_fiber hle hw rfl, p.translate_mem_fiber hle hw (p.homogeneous i).symm⟩

/-- The coordinatewise minimum of translated relatively prime terms is the
translating exponent vector. -/
private theorem translated_terms_min (i : Fin 5) (w : Fin 4 → ℕ) (k : Fin 4) :
    min ((w + p.left i) k) ((w + p.right i) k) = w k := by
  change min (w k + p.left i k) (w k + p.right i k) = w k
  rcases p.left_right_disjoint i k with h | h
  · rw [h, add_zero, min_eq_left (Nat.le_add_right _ _)]
  · rw [h, add_zero, min_eq_right (Nat.le_add_right _ _)]

private theorem translate_eq_of_pair_eq {i j : Fin 5} {v w : Fin 4 → ℕ}
    (h : ({v + p.left i, v + p.right i} : Set (Fin 4 → ℕ)) =
      {w + p.left j, w + p.right j}) : v = w := by
  funext k
  rw [← p.translated_terms_min i v k, ← p.translated_terms_min j w k]
  rcases Set.pair_eq_pair_iff.mp h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
  · rw [hl, hr, min_comm]

private theorem relation_fiber_ncard (hm : p.Markov) (i : Fin 5) :
    (fiber p.n (p.degree i)).ncard = 2 := by
  rw [p.relation_fiber hm i, Set.ncard_pair (p.left_ne_right i)]

/-- Lemma 2.2: a positive difference of relation degrees has no factorization. -/
theorem relation_difference_empty (hm : p.Markov) {i j : Fin 5} (hij : i ≠ j)
    (hle : p.degree j ≤ p.degree i) :
    fiber p.n (p.degree i - p.degree j) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hpos : 0 < p.degree i - p.degree j :=
    Nat.sub_pos_of_lt (lt_of_le_of_ne hle (fun h => hij (p.degree_injective hm h.symm)))
  obtain ⟨hleft, hright⟩ := p.translate_relation_terms_mem_fiber j hle hw
  have hpair : ({w + p.left j, w + p.right j} : Set (Fin 4 → ℕ)) =
      {p.left i, p.right i} := by
    rw [p.relation_fiber hm i] at hleft hright
    apply Set.eq_of_subset_of_ncard_le (Set.pair_subset hleft hright)
    rw [Set.ncard_pair (p.left_ne_right i),
      Set.ncard_pair (fun he => p.left_ne_right j (add_left_cancel he))]
  have hwzero : w = 0 := p.translate_eq_of_pair_eq (i := j) (j := i) (by
    simpa only [zero_add] using hpair)
  change weightedDegree p.n w = p.degree i - p.degree j at hw
  simp [hwzero, weightedDegree] at hw
  omega

private def cycleRemainder (i : Fin 4) : Fin 4 → ℕ :=
  (![![0, 0, 0, p.b 3], ![p.b 0, 0, 0, 0], ![0, p.b 1, 0, 0],
     ![0, 0, p.b 2, 0]] : Fin 4 → Fin 4 → ℕ) i

private theorem cycle_left (i : Fin 4) :
    p.cycleMonomial i = p.cycleRemainder i + p.left (Fin.castSucc i) := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [cycleMonomial, cycleRemainder, leftExponents, Fin.castSucc, add_comm]

private theorem cycle_right (i : Fin 4) :
    p.cycleMonomial (i + 3) = p.cycleRemainder i + p.right (Fin.castSucc i) := by
  funext k
  fin_cases i <;> fin_cases k <;>
    simp [cycleMonomial, cycleRemainder, rightExponents, Fin.castSucc, Fin.add_def, add_comm]

private theorem next_prev (i : Fin 4) : i + 1 + 3 = i := by
  fin_cases i <;> decide

private theorem prev_next (i : Fin 4) : i + 3 + 1 = i := by
  fin_cases i <;> decide

theorem cycle_monomial_degree (i : Fin 4) :
    weightedDegree p.n (p.cycleMonomial i) = p.cycleDegree := by
  have hstep (j : Fin 4) :
      weightedDegree p.n (p.cycleMonomial j) =
        weightedDegree p.n (p.cycleMonomial (j + 3)) := by
    rw [p.cycle_left j, p.cycle_right j, weightedDegree_add, weightedDegree_add]
    exact congrArg _ (p.homogeneous (Fin.castSucc j))
  fin_cases i
  · rfl
  · exact hstep 1
  · exact (hstep 2).trans (hstep 1)
  · exact (hstep 3).trans ((hstep 2).trans (hstep 1))

theorem cycleMonomial_injective : Function.Injective p.cycleMonomial := by
  intro i j h
  have ha0 := p.a_pos 0
  have ha1 := p.a_pos 1
  have ha2 := p.a_pos 2
  have ha3 := p.a_pos 3
  have hb0 := p.b_pos 0
  have hb1 := p.b_pos 1
  have hb2 := p.b_pos 2
  have hb3 := p.b_pos 3
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exfalso
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp [cycleMonomial] at h0 h1 h2 h3
      omega

set_option maxHeartbeats 5000000 in
/-- At a cycle monomial only the two indicated relation terms can divide it. -/
private theorem cycle_move_le {k : Fin 4} {i : Fin 5} {s : Bool}
    (h : p.moveTerm i s ≤ p.cycleMonomial k) :
    (i = Fin.castSucc k ∧ s = true) ∨ (i = Fin.castSucc (k + 1) ∧ s = false) := by
  have ha0 := p.a_pos 0
  have ha1 := p.a_pos 1
  have ha2 := p.a_pos 2
  have ha3 := p.a_pos 3
  have hb0 := p.b_pos 0
  have hb1 := p.b_pos 1
  have hb2 := p.b_pos 2
  have hb3 := p.b_pos 3
  cases s <;> fin_cases k <;> fin_cases i
  all_goals
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | exfalso
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp [moveTerm, leftExponents, rightExponents, cycleMonomial] at h0 h1 h2 h3
      omega

private theorem moveTerm_le_of_add {i : Fin 5} {s : Bool} {w u : Fin 4 → ℕ}
    (h : w + p.moveTerm i s = u) : p.moveTerm i s ≤ u := by
  intro k
  have hk := congrFun h k
  simp only [Pi.add_apply] at hk
  change p.moveTerm i s k ≤ u k
  rw [← hk]
  exact Nat.le_add_left _ _

private theorem cycle_move_target {i : Fin 4} {r : Fin 5} {w v : Fin 4 → ℕ}
    {side : Bool} (hu : p.cycleMonomial i = w + p.moveTerm r side)
    (hv : v = w + p.moveTerm r (!side)) :
    (r = i.castSucc ∧ v = p.cycleMonomial (i + 3)) ∨
      (r = (i + 1).castSucc ∧ v = p.cycleMonomial (i + 1)) := by
  rcases p.cycle_move_le (p.moveTerm_le_of_add hu.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine Or.inl ⟨rfl, ?_⟩
    have hw := add_right_cancel (hu.symm.trans (p.cycle_left i))
    simpa only [moveTerm, Bool.not_true, Bool.false_eq_true, if_false, hw,
      ← p.cycle_right i] using hv
  · refine Or.inr ⟨rfl, ?_⟩
    have hright := p.cycle_right (i + 1)
    rw [next_prev] at hright
    have hw := add_right_cancel (hu.symm.trans hright)
    simpa only [moveTerm, Bool.not_false, if_true, hw, ← p.cycle_left (i + 1)] using hv

private theorem cycle_adj_target {i : Fin 4} {v : Fin 4 → ℕ}
    (h : p.Adj (p.cycleMonomial i) v) :
    v = p.cycleMonomial (i + 3) ∨ v = p.cycleMonomial (i + 1) := by
  obtain ⟨r, w, s, hu, hv⟩ := p.adj_iff_move.mp h
  exact (p.cycle_move_target hu hv).imp And.right And.right

/-- An edge in the displayed cycle carries the relation indexed by the
vertex whose pure power occurs in that edge. -/
theorem cycle_labeled_adjacency (i j : Fin 4) (r : Fin 5) :
    (∃ w : Fin 4 → ℕ,
      (p.cycleMonomial i = w + p.left r ∧ p.cycleMonomial j = w + p.right r) ∨
      (p.cycleMonomial i = w + p.right r ∧ p.cycleMonomial j = w + p.left r)) ↔
      (j = i + 1 ∧ r = j.castSucc) ∨ (i = j + 1 ∧ r = i.castSucc) := by
  constructor
  · rintro ⟨w, h⟩
    have htarget : (r = i.castSucc ∧ p.cycleMonomial j = p.cycleMonomial (i + 3)) ∨
        (r = (i + 1).castSucc ∧ p.cycleMonomial j = p.cycleMonomial (i + 1)) := by
      rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact p.cycle_move_target (side := true) hi hj
      · exact p.cycle_move_target (side := false) hi hj
    rcases htarget with ⟨hr, hj⟩ | ⟨hr, hj⟩
    · have he := p.cycleMonomial_injective hj
      exact Or.inr ⟨by rw [he, prev_next], hr⟩
    · have he := p.cycleMonomial_injective hj
      exact Or.inl ⟨he, hr.trans (congrArg Fin.castSucc he.symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨p.cycleRemainder (i + 1), Or.inr ⟨?_, p.cycle_left (i + 1)⟩⟩
      simpa only [next_prev] using p.cycle_right (i + 1)
    · refine ⟨p.cycleRemainder (j + 1), Or.inl ⟨p.cycle_left (j + 1), ?_⟩⟩
      simpa only [next_prev] using p.cycle_right (j + 1)

/-- Lemma 2.3: the four monomials on the displayed cycle form the entire fiber. -/
theorem cycle_fiber (hm : p.Markov) :
    fiber p.n p.cycleDegree = Set.range p.cycleMonomial := by
  ext u
  change weightedDegree p.n u = p.cycleDegree ↔ _
  constructor
  · intro hu
    have hpath : Relation.ReflTransGen p.Adj (p.cycleMonomial 0) u := hm hu.symm
    clear hu
    induction hpath with
    | refl => exact ⟨0, rfl⟩
    | tail _ hadj ih =>
      obtain ⟨i, rfl⟩ := ih
      rcases p.cycle_adj_target hadj with h | h
      · exact ⟨i + 3, h.symm⟩
      · exact ⟨i + 1, h.symm⟩
  · rintro ⟨i, rfl⟩
    exact p.cycle_monomial_degree i

/-- Lemma 2.3: the edges of that fiber are exactly the edges of the displayed cycle. -/
theorem cycle_adjacency (i j : Fin 4) :
    p.Adj (p.cycleMonomial i) (p.cycleMonomial j) ↔ j = i + 1 ∨ i = j + 1 := by
  constructor
  · rintro ⟨r, hedge⟩
    exact ((p.cycle_labeled_adjacency i j r).mp hedge).imp And.left And.left
  · rintro (h | h)
    · exact ⟨j.castSucc, (p.cycle_labeled_adjacency i j j.castSucc).mpr (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨i.castSucc, (p.cycle_labeled_adjacency i j i.castSucc).mpr (Or.inr ⟨h, rfl⟩)⟩

private theorem cycle_fiber_ncard (hm : p.Markov) :
    (fiber p.n p.cycleDegree).ncard = 4 := by
  rw [p.cycle_fiber hm, Set.ncard_range_of_injective p.cycleMonomial_injective]
  simp

/-- Translating a relation into the cycle fiber gives one of the four labeled edges. -/
private theorem cycle_edge_of_translate (hm : p.Markov) {r : Fin 5} {w : Fin 4 → ℕ}
    (hleft : w + p.left r ∈ fiber p.n p.cycleDegree)
    (hright : w + p.right r ∈ fiber p.n p.cycleDegree) :
    ∃ i : Fin 4, r = i.castSucc ∧
      ({w + p.left r, w + p.right r} : Set (Fin 4 → ℕ)) =
        {p.cycleMonomial i, p.cycleMonomial (i + 3)} := by
  rw [p.cycle_fiber hm] at hleft hright
  obtain ⟨i, hi⟩ := hleft
  obtain ⟨j, hj⟩ := hright
  have hedge := (p.cycle_labeled_adjacency i j r).mp ⟨w, Or.inl ⟨hi, hj⟩⟩
  rcases hedge with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · refine ⟨i + 1, hr, ?_⟩
    rw [← hi, ← hj, next_prev, Set.pair_comm]
  · refine ⟨j + 1, hr, ?_⟩
    rw [← hi, ← hj, next_prev]

/-- Lemma 2.4: the cycle degree comes after the four pure-power relation degrees,
and each of the four differences has a unique factorization. -/
theorem cycle_difference_unique (hm : p.Markov) (i : Fin 4) :
    p.degree (Fin.castSucc i) < p.cycleDegree ∧
      ∃! u, u ∈ fiber p.n (p.cycleDegree - p.degree (Fin.castSucc i)) := by
  have hdeg : p.cycleDegree = weightedDegree p.n (p.cycleRemainder i) +
      p.degree (Fin.castSucc i) := by
    rw [← p.cycle_monomial_degree i, p.cycle_left i, weightedDegree_add, degree]
  have hle : p.degree (Fin.castSucc i) ≤ p.cycleDegree := by omega
  have hne : p.degree (Fin.castSucc i) ≠ p.cycleDegree := by
    intro he
    have hcard := p.relation_fiber_ncard hm (Fin.castSucc i)
    rw [he, p.cycle_fiber_ncard hm] at hcard
    omega
  refine ⟨lt_of_le_of_ne hle hne, p.cycleRemainder i, ?_, ?_⟩
  · change weightedDegree p.n (p.cycleRemainder i) =
      p.cycleDegree - p.degree (Fin.castSucc i)
    omega
  · intro w hw
    obtain ⟨hleft, hright⟩ := p.translate_relation_terms_mem_fiber (Fin.castSucc i) hle hw
    obtain ⟨j, hlab, hedge⟩ := p.cycle_edge_of_translate hm hleft hright
    obtain rfl := Fin.castSucc_inj.mp hlab
    refine p.translate_eq_of_pair_eq (i := Fin.castSucc i) (j := Fin.castSucc i) ?_
    rw [← p.cycle_left i, ← p.cycle_right i]
    exact hedge

private theorem castSucc_ne_fifth (i : Fin 4) : (Fin.castSucc i : Fin 5) ≠ 4 := by
  fin_cases i <;> decide

/-- Lemma 2.4: the absolute difference with the fifth relation degree is a gap. -/
theorem cycle_last_difference_empty (hm : p.Markov) :
    fiber p.n (max p.cycleDegree (p.degree 4) - min p.cycleDegree (p.degree 4)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  rcases le_total p.cycleDegree (p.degree 4) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hw
    have htranslated (v : Fin 4 → ℕ) (hv : v ∈ fiber p.n p.cycleDegree) :
        w + v ∈ fiber p.n (p.degree 4) := p.translate_mem_fiber hle hw hv
    have hinj : Set.InjOn (fun v : Fin 4 → ℕ => w + v) (fiber p.n p.cycleDegree) :=
      fun _ _ _ _ he => add_left_cancel he
    have hfinite : (fiber p.n (p.degree 4)).Finite := by
      rw [p.relation_fiber hm]
      exact Set.toFinite _
    have hcard := Set.ncard_le_ncard_of_injOn _ htranslated hinj hfinite
    rw [p.cycle_fiber_ncard hm, p.relation_fiber_ncard hm 4] at hcard
    omega
  · rw [max_eq_left hle, min_eq_right hle] at hw
    obtain ⟨hleft, hright⟩ := p.translate_relation_terms_mem_fiber 4 hle hw
    obtain ⟨j, hlabel, _⟩ := p.cycle_edge_of_translate hm hleft hright
    exact castSucc_ne_fifth j hlabel.symm

/-- The five relation degrees followed by the cycle degree. -/
def selectedDegree : Fin 6 → ℕ := Fin.lastCases p.cycleDegree p.degree

private theorem relation_ne_cycle (hm : p.Markov) (i : Fin 5) :
    p.degree i ≠ p.cycleDegree := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change p.degree 4 ≠ p.cycleDegree
    intro he
    have he' := p.cycle_last_difference_empty hm
    rw [he, max_self, min_self, Nat.sub_self] at he'
    have hz : (0 : Fin 4 → ℕ) ∈ fiber p.n 0 := by simp [fiber, weightedDegree]
    rw [he'] at hz
    exact hz
  · exact ne_of_lt (p.cycle_difference_unique hm j).1

/-- Corollary 2.6: the six displayed degrees are distinct. -/
theorem selectedDegree_injective (hm : p.Markov) :
    Function.Injective p.selectedDegree := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      rfl
    · simp only [selectedDegree, Fin.lastCases_last, Fin.lastCases_castSucc]
      intro h
      exact False.elim (p.relation_ne_cycle hm j h.symm)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [selectedDegree, Fin.lastCases_last, Fin.lastCases_castSucc]
      intro h
      exact False.elim (p.relation_ne_cycle hm i h)
    · simp only [selectedDegree, Fin.lastCases_castSucc]
      intro h
      exact congrArg Fin.castSucc (p.degree_injective hm h)

private theorem cycle_minus_relation_subsingleton (hm : p.Markov) (j : Fin 5) :
    p.degree j < p.cycleDegree →
      (fiber p.n (p.cycleDegree - p.degree j)).Subsingleton := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro h
    change p.degree 4 < p.cycleDegree at h
    have he := p.cycle_last_difference_empty hm
    rw [max_eq_left h.le, min_eq_right h.le] at he
    change (fiber p.n (p.cycleDegree - p.degree 4)).Subsingleton
    rw [he]
    exact Set.subsingleton_empty
  · intro _
    obtain ⟨_, u, _, huni⟩ := p.cycle_difference_unique hm j
    intro w hw v hv
    exact (huni w hw).trans (huni v hv).symm

private theorem relation_minus_cycle_subsingleton (hm : p.Markov) (i : Fin 5) :
    p.cycleDegree < p.degree i →
      (fiber p.n (p.degree i - p.cycleDegree)).Subsingleton := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro h
    change p.cycleDegree < p.degree 4 at h
    have he := p.cycle_last_difference_empty hm
    rw [max_eq_right h.le, min_eq_left h.le] at he
    change (fiber p.n (p.degree 4 - p.cycleDegree)).Subsingleton
    rw [he]
    exact Set.subsingleton_empty
  · intro h
    exact False.elim ((not_lt_of_gt (p.cycle_difference_unique hm i).1) h)

/-- Corollary 2.6: any positive difference of displayed degrees has at most
one factorization. -/
theorem positive_difference_subsingleton (hm : p.Markov) {i j : Fin 6}
    (h : p.selectedDegree j < p.selectedDegree i) :
    (fiber p.n (p.selectedDegree i - p.selectedDegree j)).Subsingleton := by
  revert h
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h
      exact (lt_irrefl _ h).elim
    · simpa only [selectedDegree, Fin.lastCases_last, Fin.lastCases_castSucc]
        using p.cycle_minus_relation_subsingleton hm j
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [selectedDegree, Fin.lastCases_last, Fin.lastCases_castSucc]
        using p.relation_minus_cycle_subsingleton hm i
    · simp only [selectedDegree, Fin.lastCases_castSucc]
      intro h
      have hne : i ≠ j := by
        intro he
        exact (lt_irrefl _ (he ▸ h))
      rw [p.relation_difference_empty hm hne h.le]
      exact Set.subsingleton_empty

end BresinskyData
end CyclotomicE4
