module

public import ComparableLadder.Tree
public import ComparableLadder.Table

@[expose] public section

namespace ComparableLadder

private def key : Slot → ℕ
  | .rootQ | .tD => 3
  | .sB => 1
  | .uC => 2
  | _ => 0

private def anchor (m : Bool) (s : Slot) :=
  if s = .stem then 0 else if m then 3 - key s else key s

private theorem key_lt (m : Bool) (s : Slot) : anchor m s < 4 := by
  cases s <;> cases m <;> decide

private theorem key_match {s t : Slot} (hs : matchSlot s = some t) :
    anchor false s = anchor true t ∧ matchSlot t = some s := by
  cases s <;> simp [matchSlot] at hs <;> subst t <;> decide

private def focus (s : Slot) (F : Trace → Trace) : Deco :=
  fun i => if i = s then F else id

set_option maxHeartbeats 1500000 in
private theorem leaf_case {s t : Slot} (m : Bool) (a b c : ℕ) (F : Trace → Trace)
    (hs : matchSlot s = some t)
    (h : ∀ i, i < 4 → i ≠ anchor m s → atomT a b c i = nilT) :
    found m a b c (focus s F) = (F (atomT a b c (anchor m s))).d := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  cases s <;> simp [matchSlot] at hs <;> subst t <;> cases m <;>
    simp [anchor,key] at h₀ h₁ h₂ h₃ <;>
    simp_all [found,traceSwitch,focus,anchor,key]

private theorem path_found {f : Extension} (hf : Valid f) (m : Bool) {s t : Slot}
    (hs : matchSlot s = some t) {a b c : ℕ}
    (ha : a ∈ (path (anchor m s) (f s)).leaves)
    (hb : b ∈ (path (anchor m s) (f s)).leaves)
    (hc : c ∈ (path (anchor m s) (f s)).leaves) :
    found m a b c (applySlots a b c f) = (traceT a b c (path (anchor m s) (f s))).d := by
  have h (i : ℕ) (h₁ : i ∉ extra (f s)) (h₂ : i ≠ anchor m s) :
      atomT a b c i = nilT := by
    have hi : i ∉ (path (anchor m s) (f s)).leaves := by simp [path_labels,h₁,h₂]
    apply atom_empty <;> grind
  have eq : applySlots a b c f = focus s (paint a b c (f s)) := by
    funext j
    by_cases hj : j = s
    · subst j
      simp [focus,applySlots]
    simp only [applySlots,focus,ite_eq_right hj]
    exact paint_empty fun i hi => h i (fun u => hj (slot_unique hf hi u))
      (ne_of_gt ((key_lt m s).trans_le (old_bound hf hi)))
  rw [eq,path_trace]
  apply leaf_case _ _ _ _ _ hs
  exact fun i hi => h i fun u => (old_bound hf u).not_gt hi

private theorem path_clean {f : Extension} (hf : Valid f) (m : Bool) (s : Slot) :
    (path (anchor m s) (f s)).leaves.Nodup := by
  rw [path_labels,List.nodup_append]
  refine ⟨slot_clean hf s,List.nodup_singleton _,fun x hx y hy => ?_⟩
  rw [List.mem_singleton] at hy
  subst y
  exact ne_of_gt ((key_lt m s).trans_le (old_bound hf hx))

theorem chunks_forced {f g : Extension} (hf : Valid f) (hg : Valid g)
    (h : R false f = R true g) {s t : Slot} (hs : matchSlot s = some t)
    (he : ∀ x, x ∈ extra (f s) ↔ x ∈ extra (g t)) :
    List.Forall₂ Tree.Iso (f s) (g t) := by
  obtain ⟨hk,ht⟩ := key_match hs
  have eq (x : ℕ) :
      x ∈ (path (anchor false s) (f s)).leaves ↔ x ∈ (path (anchor true t) (g t)).leaves := by
    simp [path_labels,he,hk]
  have hi : Tree.Iso (path (anchor false s) (f s)) (path (anchor true t) (g t)) := by
    apply Tree.triples_determine _ _ (path_clean hf _ _) (path_clean hg _ _) eq
    intro x y z hxy hzx hzy hd
    obtain ⟨hx,hy,hz⟩ := Tree.labels hd
    rw [← trace_d,← path_found hg true ht ((eq _).mp hx) ((eq _).mp hy) ((eq _).mp hz),
      ← eq_found h hxy hzx hzy,path_found hf false hs hx hy hz,trace_d]
    exact hd
  rw [← hk] at hi
  exact path_chunks (fun u => (old_bound hf u).not_gt (key_lt _ _)) hi

theorem matches_necessary {f g : Extension} (hf : Valid f) (hg : Valid g)
    (same : (extraLabels f).toFinset = (extraLabels g).toFinset)
    (h : R false f = R true g) : Matches f g := by
  have eq (x : ℕ) : (∃ i, x ∈ extra (f i)) ↔ (∃ j, x ∈ extra (g j)) := by
    rw [← extra_iff, ← extra_iff, ← List.mem_toFinset, same, List.mem_toFinset]
  intro s
  split
  next t hs =>
    apply chunks_forced hf hg h hs
    intro x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := (eq x).mp ⟨s,hx⟩
      have ht := label_forced hf hg hx hj h
      rw [hs,Option.some.injEq] at ht
      exact ht.symm ▸ hj
    · intro hx
      obtain ⟨i,hi⟩ := (eq x).mpr ⟨t,hx⟩
      have ht := (key_match (label_forced hf hg hi hx h)).2
      rw [(key_match hs).2,Option.some.injEq] at ht
      exact ht.symm ▸ hi
  next hs =>
    constructor
    · rw [← extra_empty]
      by_contra hh
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hh
      obtain ⟨j,hj⟩ := (eq x).mp ⟨s,hx⟩
      have ht := label_forced hf hg hx hj h
      simp [hs] at ht
    · rw [← extra_empty]
      by_contra hh
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hh
      obtain ⟨i,hi⟩ := (eq x).mpr ⟨s,hx⟩
      have ht := (key_match (label_forced hf hg hi hx h)).2
      simp [hs] at ht

end ComparableLadder
