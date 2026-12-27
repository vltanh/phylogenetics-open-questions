module

public import ComparableLadder.Trace

@[expose] public section

namespace ComparableLadder

variable {a b c e : ℕ} {f g : Extension} {s t : Slot}

theorem all_slots (s : Slot) : s ∈ slots := by cases s <;> decide

theorem extra_iff : e ∈ extraLabels f ↔ ∃ i, e ∈ extra (f i) := by
  simp [extraLabels,extra,List.mem_flatMap,all_slots]

theorem old_bound (hf : Valid f) (h : e ∈ extra (f s)) : 4 ≤ e :=
  hf.2 e (extra_iff.mpr ⟨s,h⟩)

theorem slot_clean (hf : Valid f) (i : Slot) : (extra (f i)).Nodup :=
  (List.nodup_flatMap.mp hf.1).1 i (all_slots i)

theorem slot_unique (hf : Valid f) (hs : e ∈ extra (f s)) (ht : e ∈ extra (f t)) : s = t := by
  by_contra h
  have hdis := (List.nodup_flatMap.mp hf.1).2
  let _ : Std.Symm (Function.onFun List.Disjoint fun x => extra (f x)) :=
    ⟨fun _ _ hd => List.Disjoint.symm hd⟩
  change List.Pairwise (Function.onFun List.Disjoint fun x => extra (f x)) slots at hdis
  exact List.disjoint_left.mp (hdis.forall (all_slots s) (all_slots t) h) hs ht

theorem leaves_nonempty (t : Tree) : t.leaves ≠ [] := by
  induction t <;> simp_all [Tree.leaves]

theorem extra_empty (ts : List Tree) : extra ts = [] ↔ ts = [] := by
  cases ts <;> simp [extra,leaves_nonempty]

theorem trace_empty {u : Tree} (h : ∀ i ∈ u.leaves, atomT a b c i = nilT) :
    traceT a b c u = nilT := by
  induction u with
  | leaf x => exact h x (by simp [Tree.leaves])
  | fork l r hl hr =>
    rw [traceT,hl (fun i hi => h i (by simp [Tree.leaves,hi])),
      hr (fun i hi => h i (by simp [Tree.leaves,hi])),nil_left]

theorem paint_empty {ts : List Tree} (h : ∀ i ∈ extra ts, atomT a b c i = nilT) :
    paint a b c ts = id := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    have he : extra (u :: us) = u.leaves ++ extra us := by simp [extra]
    rw [he] at h
    funext v
    change pairT (traceT a b c u) (paint a b c us v) = v
    rw [trace_empty (fun i hi => h i (List.mem_append_left _ hi)),nil_left,
        ih (fun i hi => h i (List.mem_append_right _ hi))]
    rfl

theorem atom_empty {i : ℕ} (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) :
    atomT a b c i = nilT := by
  simp [atomT,nilT,ha,hb,hc]

private theorem trace_only {u : Tree} (he : e ∈ u.leaves) (hn : u.leaves.Nodup)
    (h : ∀ i ∈ u.leaves, i ≠ e → atomT a b c i = nilT) :
    traceT a b c u = atomT a b c e := by
  induction u with
  | leaf x =>
    simp [Tree.leaves] at he
    subst x
    rfl
  | fork l r hl hr =>
    rw [Tree.leaves] at he hn h
    obtain ⟨nl,nr,hd⟩ := List.nodup_append.mp hn
    rcases List.mem_append.mp he with he | he
    · rw [traceT,hl he nl (fun i hi => h i (List.mem_append_left _ hi)),
        trace_empty (fun i hi => h i (List.mem_append_right _ hi) (hd e he i hi).symm),nil_right]
    · rw [traceT,hr he nr (fun i hi => h i (List.mem_append_right _ hi)),
        trace_empty (fun i hi => h i (List.mem_append_left _ hi) (hd i hi e he)),nil_left]

private theorem paint_only {ts : List Tree} (he : e ∈ extra ts) (hn : (extra ts).Nodup)
    (h : ∀ i ∈ extra ts, i ≠ e → atomT a b c i = nilT) :
    paint a b c ts = pairT (atomT a b c e) := by
  induction ts with
  | nil => simp [extra] at he
  | cons u us ih =>
    have hd : extra (u :: us) = u.leaves ++ extra us := by simp [extra]
    rw [hd] at he hn h
    obtain ⟨nl,nr,hd⟩ := List.nodup_append.mp hn
    funext v
    change pairT (traceT a b c u) (paint a b c us v) = _
    rcases List.mem_append.mp he with he | he
    · rw [trace_only he nl (fun i hi => h i (List.mem_append_left _ hi)),
        paint_empty (fun i hi => h i (List.mem_append_right _ hi) (hd e he i hi).symm)]
      rfl
    · rw [ih he nr (fun i hi => h i (List.mem_append_right _ hi)),
        trace_empty (fun i hi => h i (List.mem_append_left _ hi) (hd i hi e he)),nil_left]

theorem probe_eq (hf : Valid f) (he : e ∈ extra (f s))
    (h : ∀ i, 4 ≤ i → i ≠ e → atomT a b c i = nilT) :
    applySlots a b c f = probe s a b c e := by
  funext j
  by_cases hj : j = s
  · subst j
    funext v
    rw [applySlots,probe,ite_eq_left rfl,paint_only he (slot_clean hf s)
      (fun i hi => h i (old_bound hf hi))]
  funext v
  rw [applySlots,probe,ite_eq_right hj,paint_empty (fun i hi =>
    h i (old_bound hf hi) (fun hie => hj (slot_unique hf (hie ▸ hi) he)))]
  rfl

end ComparableLadder
