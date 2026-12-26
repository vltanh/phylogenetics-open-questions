module
public import TrinetBlocks.Defs

public noncomputable section
namespace TrinetBlocks

theorem leaves_smartFork (a b : Tree) : leaves (smartFork a b) = leaves a ++ leaves b := by
  unfold smartFork
  split_ifs with ha hb
  · subst a; simp [leaves]
  · subst b; simp [leaves]
  · rfl

theorem forestLeaves_prepend (a : Tree) (f : Forest) :
    forestLeaves (prepend a f) = leaves a ++ forestLeaves f := by
  unfold prepend
  split_ifs with ha
  · subst a; simp [leaves]
  · rfl

theorem leaves_items (f : Forest) : f.items.flatMap leaves = forestLeaves f := by
  cases f with
  | nil => rfl
  | cons a f => simp [Forest.items, forestLeaves, leaves_items f]

theorem leaves_present (a : Tree) : (present a).flatMap leaves = leaves a := by
  unfold present
  split_ifs with h
  · subst a; rfl
  · simp

theorem flatMap_leaves_slots (b : Tree) (l r : Forest) :
    (present b ++ l.items ++ r.items).flatMap leaves = leaves b ++ forestLeaves l ++ forestLeaves r := by
  simp only [List.flatMap_append, leaves_present, leaves_items]

theorem leaves_smartGall (b : Tree) (l r : Forest) :
    leaves (smartGall b l r) = leaves b ++ forestLeaves l ++ forestLeaves r := by
  rw [← flatMap_leaves_slots b l r]
  unfold smartGall
  generalize h : present b ++ l.items ++ r.items = slots
  rcases slots with _ | ⟨x, _ | ⟨y, tail⟩⟩
  · rfl
  · simp
  · change leaves (.gall b l r) = (x :: y :: tail).flatMap leaves
    rw [← h]
    exact (flatMap_leaves_slots b l r).symm

mutual

theorem leaves_trace (A : Finset Nat) (t : Tree) :
    leaves (trace A t) = (leaves t).filter (fun x => decide (x ∈ A)) := by
  cases t with
  | empty => rfl
  | tip n => by_cases h : n ∈ A <;> simp [trace, leaves, h]
  | fork a b => rw [trace, leaves_smartFork, leaves, List.filter_append, leaves_trace, leaves_trace]
  | gall b l r =>
    rw [trace, leaves_smartGall, leaves, List.filter_append, List.filter_append, leaves_trace,
      leaves_traceF, leaves_traceF]

theorem leaves_traceF (A : Finset Nat) (f : Forest) :
    forestLeaves (traceF A f) = (forestLeaves f).filter (fun x => decide (x ∈ A)) := by
  cases f with
  | nil => rfl
  | cons a f =>
    rw [traceF, forestLeaves_prepend, forestLeaves, List.filter_append, leaves_trace, leaves_traceF]

end

theorem taxa_trace (A : Finset Nat) (t : Tree) : taxa (trace A t) = taxa t ∩ A := by
  ext x
  simp [taxa, leaves_trace]

theorem legal_smartFork (ordinary : Bool) {a b : Tree}
    (ha : legal ordinary a) (hb : legal ordinary b) : legal ordinary (smartFork a b) := by
  unfold smartFork
  split_ifs with h₁ h₂
  · exact hb
  · exact ha
  · exact ⟨h₁, h₂, ha, hb⟩

theorem forestLegal_prepend (ordinary : Bool) {a : Tree} {f : Forest}
    (ha : legal ordinary a) (hf : forestLegal ordinary f) : forestLegal ordinary (prepend a f) := by
  unfold prepend
  split_ifs with he
  · exact hf
  · exact ⟨he, ha, hf⟩

private theorem forestLegal_items (ordinary : Bool) {f : Forest} (h : forestLegal ordinary f) :
    ∀ t ∈ f.items, legal ordinary t := by
  cases f with
  | nil => simp [Forest.items]
  | cons a f =>
    obtain ⟨_, ha, hf⟩ := h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ha
    · exact forestLegal_items ordinary hf t ht

theorem legal_smartGall (ordinary : Bool) {b : Tree} {l r : Forest}
    (hb : legal ordinary b) (hl : forestLegal ordinary l) (hr : forestLegal ordinary r)
    (hbot : ordinary = true → b ≠ .empty) : legal ordinary (smartGall b l r) := by
  have h (t : Tree) (ht : t ∈ present b ++ l.items ++ r.items) : legal ordinary t := by
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · unfold present at ht
        split_ifs at ht
        · simp at ht
        · simpa using (show t = b → legal ordinary t from fun he => he ▸ hb) (by simpa using ht)
      · exact forestLegal_items ordinary hl t ht
    · exact forestLegal_items ordinary hr t ht
  unfold smartGall
  generalize hs : present b ++ l.items ++ r.items = slots at *
  rcases slots with _ | ⟨x, _ | ⟨y, tail⟩⟩
  · exact trivial
  · exact h x (by simp)
  · exact ⟨hbot, by simp [hs], hb, hl, hr⟩

mutual

theorem legal_trace (A : Finset Nat) (t : Tree) (h : legal false t) : legal false (trace A t) := by
  cases t with
  | empty => trivial
  | tip n => by_cases h : n ∈ A <;> simp [trace, legal, h]
  | fork a b =>
    obtain ⟨_, _, ha, hb⟩ := h
    rw [trace]
    exact legal_smartFork _ (legal_trace A a ha) (legal_trace A b hb)
  | gall b l r =>
    obtain ⟨_, _, hb, hl, hr⟩ := h
    rw [trace]
    exact legal_smartGall _ (legal_trace A b hb) (legal_traceF A l hl) (legal_traceF A r hr)
      (by simp)

theorem legal_traceF (A : Finset Nat) (f : Forest) (h : forestLegal false f) :
    forestLegal false (traceF A f) := by
  cases f with
  | nil => trivial
  | cons a f =>
    obtain ⟨_, ha, hf⟩ := h
    rw [traceF]
    exact forestLegal_prepend _ (legal_trace A a ha) (legal_traceF A f hf)

end

theorem trace_state {X : Finset Nat} {d : Tree} (hd : State X d) (Y : Finset Nat) :
    State (X ∩ Y) (trace Y d) := by
  obtain ⟨hlegal, hn, htaxa⟩ := hd
  exact ⟨legal_trace Y d hlegal, by rw [leaves_trace]; exact hn.filter _,
    (taxa_trace Y d).trans (congrArg (· ∩ Y) htaxa)⟩


theorem trace_smartFork (A : Finset Nat) (a b : Tree) :
    trace A (smartFork a b) = smartFork (trace A a) (trace A b) := by
  by_cases ha : a = .empty
  · subst a; simp [smartFork, trace]
  by_cases hb : b = .empty
  · subst b
    by_cases h : trace A a = .empty <;> simp [smartFork, trace, ha, h]
  simp [smartFork, ha, hb, trace]

theorem trace_prepend (A : Finset Nat) (a : Tree) (f : Forest) :
    traceF A (prepend a f) = prepend (trace A a) (traceF A f) := by
  by_cases h : a = .empty
  · subst a; simp [prepend, trace]
  · simp [prepend, traceF, h]

@[expose] def mapChildren (f : Tree → Tree) (xs : List Tree) : List Tree :=
  (xs.map f).filter (fun t => decide (t ≠ .empty))

theorem present_mapChildren (f : Tree → Tree) (h : f .empty = .empty) (t : Tree) :
    present (f t) = mapChildren f (present t) := by
  by_cases ht : t = .empty
  · subst t; simp [present, mapChildren, h]
  · by_cases h' : f t = .empty <;> simp [present, mapChildren, ht, h']

theorem items_prepend (a : Tree) (f : Forest) :
    (prepend a f).items = present a ++ f.items := by
  by_cases ha : a = .empty <;> simp [prepend, present, Forest.items, ha]

private abbrev selectChildren (A : Finset Nat) := mapChildren (trace A)

private theorem present_trace (A : Finset Nat) (t : Tree) :
    present (trace A t) = selectChildren A (present t) := by
  exact present_mapChildren (trace A) rfl t

private theorem items_traceF (A : Finset Nat) (f : Forest) :
    (traceF A f).items = selectChildren A f.items := by
  cases f with
  | nil => rfl
  | cons a f =>
    rw [traceF, Forest.items]
    have ih := items_traceF A f
    by_cases h : trace A a = .empty <;>
      simp [prepend, h, Forest.items, selectChildren, mapChildren] <;>
      simpa [selectChildren, mapChildren] using ih

private theorem slots_trace (A : Finset Nat) (b : Tree) (l r : Forest) :
    present (trace A b) ++ (traceF A l).items ++ (traceF A r).items =
      selectChildren A (present b ++ l.items ++ r.items) := by
  rw [present_trace, items_traceF, items_traceF]
  simp [selectChildren, mapChildren, List.filter_append]

theorem trace_smartGall (A : Finset Nat) (b : Tree) (l r : Forest) :
    trace A (smartGall b l r) = smartGall (trace A b) (traceF A l) (traceF A r) := by
  conv_lhs => rw [smartGall]
  cases hs : present b ++ l.items ++ r.items with
  | nil =>
    rw [smartGall, slots_trace, hs]
    rfl
  | cons a tail =>
    cases tail with
    | nil =>
      rw [smartGall, slots_trace, hs]
      by_cases h : trace A a = .empty <;> simp [selectChildren, mapChildren, h]
    | cons d tail =>
      rfl

mutual

theorem trace_comp (d : Tree) (A B : Finset Nat) :
    trace B (trace A d) = trace (A ∩ B) d := by
  cases d with
  | empty => rfl
  | tip x =>
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [trace, ha, hb]
  | fork a b => rw [trace, trace_smartFork, trace_comp, trace_comp, trace]
  | gall b l r =>
    rw [trace, trace_smartGall, trace_comp b, trace_compF l, trace_compF r, trace]

theorem trace_compF (f : Forest) (A B : Finset Nat) :
    traceF B (traceF A f) = traceF (A ∩ B) f := by
  cases f with
  | nil => rfl
  | cons a f =>
    rw [traceF, trace_prepend, trace_comp a, trace_compF f, traceF]

end

end TrinetBlocks
