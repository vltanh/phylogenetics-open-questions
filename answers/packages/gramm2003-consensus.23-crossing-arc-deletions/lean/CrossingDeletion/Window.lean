module
public import CrossingDeletion.Rank
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

theorem window_card (a : List ℕ) (u ka kb : ℕ) : (window a u ka kb).card ≤ ka+kb+1 := by
  have h : (window a u ka kb).card ≤ (Icc (u-kb) (u+ka)).card := by
    apply card_le_card_of_injOn (fun x => a.idxOf x)
    · intro x hx
      have z := (mem_filter.mp hx).2
      exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr z.2,z.1⟩
    intro x hx _ _ he
    exact (List.idxOf_inj (List.mem_toFinset.mp (mem_filter.mp hx).1)).mp he
  rw [Nat.card_Icc] at h
  omega

theorem options_count {α : Type} (f : ℕ → Option α) (ha : a.Nodup) :
    (a.filterMap f).length = (a.toFinset.filter fun x => (f x).isSome).card := by
  induction a with
  | nil => simp
  | cons x a ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp ha
    have hn : x ∉ a.toFinset.filter (fun y => (f y).isSome) := by simp [hx]
    rw [List.filterMap_cons,List.toFinset_cons,filter_insert]
    cases f x <;> simp [ih ha,card_insert_of_notMem hn]

theorem bounded_flat {α : Type} (f : ℕ → List α) (B : Finset ℕ)
    (ha : a.Nodup) (key : ∀ i ∈ a, (f i).length ≤ 1 ∧ ((f i).length ≠ 0 → i ∈ B)) :
    (a.flatMap f).length ≤ (a.toFinset ∩ B).card := by
  induction a with
  | nil => simp
  | cons x a ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp ha
    have z := key x (List.mem_cons_self ..)
    have r := ih ha (fun i h => key i (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,List.length_append,List.toFinset_cons]
    by_cases h : x ∈ B
    · have hn : x ∉ a.toFinset ∩ B := by simp [hx]
      rw [insert_inter_of_mem h,card_insert_of_notMem hn]
      omega
    rw [insert_inter_of_notMem h]
    have := not_imp_comm.mp z.2 h
    omega

theorem choice_count (s t : Word) (ka kb : ℕ) (e : Pair)
    (hs : Valid s) (_ht : Valid t) (_hl : e.1 ∈ t.pos) (_hr : e.2 ∈ t.pos)
    (_he : t.arc e.1 e.2) : (Choices s t ka kb e).length ≤ ka + kb + 3 := by
  let B := window s.pos (t.pos.idxOf e.1) ka kb
  let ok := fun (i j : ℕ) => s.arc i j ∧ s.letter i = t.letter e.1 ∧ s.letter j = t.letter e.2 ∧
        (s.pos.idxOf i ≤ t.pos.idxOf e.1 + ka ∧ t.pos.idxOf e.1 ≤ s.pos.idxOf i + kb) ∧
        (s.pos.idxOf j ≤ t.pos.idxOf e.2 + ka ∧ t.pos.idxOf e.2 ≤ s.pos.idxOf j + kb)
  let f := fun i j => if ok i j then some (Choice.keep i j) else none
  have h : (s.pos.flatMap (fun i => s.pos.filterMap (f i))).length ≤
      (s.pos.toFinset ∩ B).card := by
    apply bounded_flat _ _ hs.nd
    intro i hi
    rw [options_count _ hs.nd]
    have part (j) (hj : j ∈ s.pos.toFinset.filter fun j => (f i j).isSome) :
        j ∈ s.pos ∧ ok i j := by simpa [f] using hj
    constructor
    · apply card_le_one.mpr
      intro j hj k hk
      exact hs.2.2 i hi j (part _ hj).1 k (part _ hk).1 (.inl (part _ hj).2.1)
        (.inl (part _ hk).2.1)
    intro hn
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr hi,(part _ hj).2.2.2.2.1⟩
  have hz := h.trans ((card_le_card inter_subset_right).trans (window_card _ _ _ _))
  unfold Choices
  rw [List.length_append]
  change 2 + (s.pos.flatMap (fun i => s.pos.filterMap (f i))).length ≤ _
  omega

end CrossingDeletion
