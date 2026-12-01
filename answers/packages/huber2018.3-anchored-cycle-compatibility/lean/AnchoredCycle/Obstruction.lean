import AnchoredCycle.NormalForm

open scoped List

namespace AnchoredCycle

variable {α : Type*}

/-- Pairwise support intersections of size at most two prevent every CL3
application: its two premises share the three distinct taxa a,c,d. -/
theorem sparse_support_closed [DecidableEq α] {F : Finset (CycleQ α)}
    (hs : SparseSupport F) : CL3Closed F := by
  intro a b c d e hn hq hr
  have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
    simpa only [List.nodup_cons, List.nodup_nil, List.not_mem_nil,
      List.mem_cons, List.mem_singleton, not_or, not_false_eq_true, and_true, and_assoc] using hn
  have hqr : cycleQ a b c d ≠ cycleQ e a c d := by
    intro h
    have hb : b ∈ (cycleQ e a c d).support := by rw [← h]; simp [cycleQ]
    simp only [cycleQ, Finset.mem_insert, Finset.mem_singleton] at hb
    aesop
  have hsmall := hs _ hq _ hr hqr
  have hsub : ({a,c,d} : Finset α) ⊆
      (cycleQ a b c d).support ∩ (cycleQ e a c d).support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [cycleQ]
  have hcard : ({a,c,d} : Finset α).card = 3 := by
    apply Finset.card_triple_eq_three_iff.mpr
    aesop
  have hlarge := Finset.card_le_card hsub
  rw [hcard] at hlarge
  omega

/-- No repetition-free word can place its first entry strictly in the middle
of a displayed three-term subsequence. This is the general obstruction. -/
theorem head_not_between {h a c : α} {l : List α} (hn : (h :: l).Nodup) :
    ¬ Between (h :: l) ⟨a,h,c⟩ := by
  have aux : ∀ x y : α, ¬ ([x,h,y] <+ h :: l) := by
    intro x y hs
    by_cases hxh : x = h
    · subst x
      have hh := hn.sublist hs
      simp at hh
    · have ht : [x,h,y] <+ l := List.Sublist.of_cons_of_ne hxh hs
      exact hn.notMem (ht.subset (by simp))
  intro hb
  rcases hb with hb | hb
  · exact aux a c hb
  · exact aux c a hb

theorem fano_distinct (i : Fin 7) :
    [(fanoTriple i).left, (fanoTriple i).middle, (fanoTriple i).right].Nodup := by
  fin_cases i <;> decide

theorem fano_support_injective :
    Function.Injective (fun i : Fin 7 => (fanoInput i).support) := by decide

theorem fano_support_intersection (i j : Fin 7) (h : i ≠ j) :
    ((fanoInput i).support ∩ (fanoInput j).support).card = 2 := by
  fin_cases i <;> fin_cases j <;> simp_all [fanoInput, cycleQ]

theorem fano_sparse_support : SparseSupport fanoSystem := by
  intro q hq r hr hqr
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
  have hij : i ≠ j := by intro h; subst j; exact hqr rfl
  rw [fano_support_intersection i j hij]

theorem fano_closed : CL3Closed fanoSystem := sparse_support_closed fano_sparse_support

theorem fano_size : fanoSystem.card = 7 := by decide

/-- The Fano obstruction is uniform over all possible linear orders, with no
exhaustive enumeration or compatibility assumption in the proof. -/
theorem fano_no_order (l : List (Fin 7)) (hn : l.Nodup) (hne : l ≠ []) :
    ¬ ∀ i : Fin 7, Between l (fanoTriple i) := by
  intro h
  cases l with
  | nil => exact hne rfl
  | cons a l => exact head_not_between hn (h a)

/-- Every binary rooted-cactus representation on these seven non-anchor taxa
fails at least one of the seven input cycles. -/
theorem fano_no_network (n : Cactus (Fin 7)) (hn : On Finset.univ n) :
    ¬ ∀ i : Fin 7, Displays n (fanoTriple i) := by
  have hne : frontier n ≠ [] := by
    intro h
    have hz := hn.2.2
    have hm : (0 : Fin 7) ∈ (frontier n).toFinset := by rw [hz]; simp
    simp [h] at hm
  intro h
  exact fano_no_order (frontier n) hn.2.1 hne
    (fun i => displayed_implies_between (h i))

theorem between_reverse {l : List α} {t : Triple α} (h : Between l t) :
    Between l.reverse t := by
  rcases h with h | h
  · right
    simpa using h.reverse
  · left
    simpa using h.reverse

theorem first_not_between {l : List α} (hn : l.Nodup) (hne : l ≠ [])
    (a c : α) : ¬ Between l ⟨a,l.head hne,c⟩ := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons h l => exact head_not_between hn

theorem last_not_between {l : List α} (hn : l.Nodup) (hne : l ≠ [])
    (a c : α) : ¬ Between l ⟨a,l.getLast hne,c⟩ := by
  intro hb
  have hr := between_reverse hb
  have hrev : l.reverse ≠ [] := by simpa using hne
  have hlast : l.getLast hne = l.reverse.head hrev := by
    simp only [List.getLast_eq_head_reverse]
  rw [hlast] at hr
  exact first_not_between (List.nodup_reverse.mpr hn) hrev a c hr

/-- Both extremes fail their own designated-middle constraint.  This proves
5 as a uniform upper bound, without enumerating permutations in Lean. -/
theorem fano_at_most_five (l : List (Fin 7)) (hl : l.Perm fanoLabels) :
    (Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i))).card ≤ 5 := by
  have hn : l.Nodup := hl.nodup_iff.mpr (by decide)
  have hlen : l.length = 7 := by simpa [fanoLabels] using hl.length_eq
  have hne : l ≠ [] := by intro h; simp [h] at hlen
  let a := l.head hne
  let b := l.getLast hne
  have hab : a ≠ b := by
    intro h
    obtain ⟨x, hx⟩ := (List.Nodup.head_eq_getLast_iff hne hn).mp h
    simp [hx] at hlen
  have ha : ¬ Between l (fanoTriple a) := first_not_between hn hne _ _
  have hb : ¬ Between l (fanoTriple b) := last_not_between hn hne _ _
  have hsub : (Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i))) ⊆
      Finset.univ \ {a,b} := by
    intro i hi
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ha (Finset.mem_filter.mp hi).2
    · exact hb (Finset.mem_filter.mp hi).2
  have hbound := Finset.card_le_card hsub
  simpa [Finset.card_sdiff, hab] using hbound

theorem fano_witness_five :
    fanoWitness.Perm fanoLabels ∧
      (Finset.univ.filter (fun i : Fin 7 => Between fanoWitness (fanoTriple i))).card = 5 := by
  decide

theorem fano_exact_maximum :
    IsGreatest {s : ℕ | ∃ l : List (Fin 7), l.Perm fanoLabels ∧
      (Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i))).card = s} 5 := by
  constructor
  · exact ⟨fanoWitness, fano_witness_five.1, fano_witness_five.2⟩
  · rintro s ⟨l, hl, hs⟩
    simpa only [hs] using fano_at_most_five l hl

@[simp] theorem cyclic_mem_lift [DecidableEq α] (F : Finset (CycleQ α)) (q : CycleQ α) :
    Qnet.cyclic q ∈ liftCycles F ↔ q ∈ F := by simp [liftCycles]

theorem cut_not_mem_lift [DecidableEq α] (F : Finset (CycleQ α))
    (a b c d : α) (s t : Bool) : cutQ a b c d s t ∉ liftCycles F := by
  simp [cutQ, liftCycles]

theorem lift_closed_iff [DecidableEq α] (F : Finset (CycleQ α)) :
    QnetClosed (liftCycles F) ↔ CL3Closed F := by
  constructor
  · intro h a b c d e hn hq hr
    apply (cyclic_mem_lift F _).mp
    exact h.2.2 a b c d e hn ((cyclic_mem_lift F _).mpr hq)
      ((cyclic_mem_lift F _).mpr hr)
  · intro h
    constructor
    · intro a b c d e _ s t u hcut _
      exact (cut_not_mem_lift F a b c d s t hcut).elim
    constructor
    · intro a b c d e _ s hcut _
      exact (cut_not_mem_lift F a b c d true s hcut).elim
    · intro a b c d e hn hq hr
      exact (cyclic_mem_lift F _).mpr
        (h a b c d e hn ((cyclic_mem_lift F _).mp hq) ((cyclic_mem_lift F _).mp hr))

theorem fano_all_rules_closed : QnetClosed (liftCycles fanoSystem) := by
  exact (lift_closed_iff fanoSystem).mpr fano_closed

theorem fanoTriple_injective : Function.Injective fanoTriple := by
  intro i j h
  exact congrArg Triple.middle h

theorem fano_order_score (l : List (Fin 7)) :
    orderScore fanoConstraints fanoWeight l =
      ((Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i))).card : ℚ) := by
  classical
  unfold orderScore fanoConstraints
  rw [Finset.sum_image]
  · simp only [fanoWeight]
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i)), (1 : ℚ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : Between l (fanoTriple i) <;> simp [hi]
      _ = _ := by simp
  · intro i _ j _ h
    exact fanoTriple_injective h

/-- Exact network optimum, not merely the optimum of the surrogate order
problem.  The normal form and finite order extremum are both used. -/
theorem fano_network_exact_maximum :
    IsGreatest {s : ℚ | ∃ n : Cactus (Fin 7), On Finset.univ n ∧
      networkScore fanoConstraints fanoWeight n = s} 5 := by
  constructor
  · refine ⟨singleCycle fanoWitness, singleCycle_on (by decide) (by decide) (by decide), ?_⟩
    rw [singleCycle_score, fano_order_score, fano_witness_five.2]
    norm_num
  · rintro s ⟨n, hn, hs⟩
    have hp : (frontier n).Perm fanoLabels :=
      List.perm_of_nodup_nodup_toFinset_eq hn.2.1 (by decide)
        (by simpa only [show fanoLabels.toFinset = Finset.univ by decide] using hn.2.2)
    rw [← hs]
    calc
      networkScore fanoConstraints fanoWeight n ≤
          orderScore fanoConstraints fanoWeight (frontier n) :=
        networkScore_le_frontier _ _ (by intro t _; norm_num [fanoWeight]) _
      _ = ((Finset.univ.filter (fun i : Fin 7 => Between (frontier n) (fanoTriple i))).card : ℚ) :=
        fano_order_score _
      _ ≤ 5 := by exact_mod_cast fano_at_most_five (frontier n) hp

end AnchoredCycle
