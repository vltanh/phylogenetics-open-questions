module

public import RootDependence.Defs

@[expose] public section

namespace RootDependence

structure SearchResult where
  cost : ℕ
  traces : List PairColumns

def SearchResult.prepend (col : Finset Symbol × Finset Symbol) (r : SearchResult) : SearchResult :=
  ⟨(columnMerge col.1 col.2).1 + r.cost, r.traces.map (col :: ·)⟩

def SearchResult.choose (r s : SearchResult) : SearchResult :=
  if r.cost < s.cost then r
  else if s.cost < r.cost then s
  else ⟨r.cost, r.traces ++ s.traces⟩

def SearchResult.empty : SearchResult := ⟨0, [[]]⟩

private structure Best (P : PairColumns → Prop) (r : SearchResult) : Prop where
  inhabited : ∃ p, p ∈ r.traces
  lower : ∀ p, P p → r.cost ≤ traceCost p
  mem : ∀ p, p ∈ r.traces ↔ P p ∧ traceCost p = r.cost

private theorem best_equiv {P Q : PairColumns → Prop} {r : SearchResult}
    (h : Best P r) (he : ∀ p, P p ↔ Q p) : Best Q r := by
  refine ⟨h.inhabited, fun p hp => h.lower p ((he p).mpr hp), fun p => ?_⟩
  rw [h.mem, he p]

private theorem cost_cons (col : Finset Symbol × Finset Symbol) (p : PairColumns) :
    traceCost (col :: p) = (columnMerge col.1 col.2).1 + traceCost p := rfl

private theorem best_prepend {P : PairColumns → Prop} {r : SearchResult}
    (h : Best P r) (col : Finset Symbol × Finset Symbol) :
    Best (fun p => ∃ tail, p = col :: tail ∧ P tail) (r.prepend col) := by
  obtain ⟨p, hp⟩ := h.inhabited
  refine ⟨⟨col :: p, List.mem_map.mpr ⟨p, hp, rfl⟩⟩, ?_, ?_⟩
  · rintro _ ⟨s, rfl, hs⟩
    exact Nat.add_le_add_left (h.lower s hs) _
  · intro p
    constructor
    · intro hp
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      have hg := (h.mem s).mp hs
      exact ⟨⟨s, rfl, hg.1⟩, congrArg ((columnMerge col.1 col.2).1 + ·) hg.2⟩
    · rintro ⟨⟨s, rfl, hs⟩, he⟩
      have hh : traceCost s = r.cost := by
        change (columnMerge col.1 col.2).1 + traceCost s = (columnMerge col.1 col.2).1 + r.cost at he
        exact Nat.add_left_cancel he
      exact List.mem_map.mpr ⟨s, (h.mem s).mpr ⟨hs, hh⟩, rfl⟩

private theorem best_choose {P Q : PairColumns → Prop} {r s : SearchResult}
    (hr : Best P r) (hs : Best Q s) : Best (fun p => P p ∨ Q p) (r.choose s) := by
  unfold SearchResult.choose
  split
  · rename_i hlt
    refine ⟨hr.inhabited, fun p hp => hp.elim (hr.lower p) (fun h => hlt.le.trans (hs.lower p h)), ?_⟩
    intro p
    rw [hr.mem]
    exact ⟨fun ⟨hp, he⟩ => ⟨Or.inl hp, he⟩, fun ⟨hp, he⟩ => ⟨hp.elim id (fun h =>
      False.elim (by have hh := hs.lower p h; omega)), he⟩⟩
  · rename_i hge
    split
    · rename_i hlt
      refine ⟨hs.inhabited, fun p hp => hp.elim (fun h => hlt.le.trans (hr.lower p h)) (hs.lower p), ?_⟩
      intro p
      rw [hs.mem]
      exact ⟨fun ⟨hp, he⟩ => ⟨Or.inr hp, he⟩, fun ⟨hp, he⟩ => ⟨hp.elim (fun h =>
        False.elim (by have hh := hr.lower p h; omega)) id, he⟩⟩
    · rename_i hsr
      have he : r.cost = s.cost := by omega
      obtain ⟨p, hp⟩ := hr.inhabited
      refine ⟨⟨p, List.mem_append.mpr (Or.inl hp)⟩,
        fun p h => h.elim (hr.lower p) (fun hp => he ▸ hs.lower p hp), ?_⟩
      intro p
      change p ∈ r.traces ++ s.traces ↔ (P p ∨ Q p) ∧ traceCost p = r.cost
      rw [List.mem_append, hr.mem, hs.mem, ← he]
      tauto

private def naive : Profile → Profile → SearchResult
  | [], [] => SearchResult.empty
  | u :: us, [] => (naive us []).prepend (u, gapColumn)
  | [], v :: vs => (naive [] vs).prepend (gapColumn, v)
  | u :: us, v :: vs =>
    ((naive us vs).prepend (u, v)).choose
      (((naive us (v :: vs)).prepend (u, gapColumn)).choose
        ((naive (u :: us) vs).prepend (gapColumn, v)))
termination_by u v => u.length + v.length

private theorem naive_best (u v : Profile) : Best (Trace u v ·) (naive u v) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [naive]
      refine ⟨⟨[], by simp [SearchResult.empty]⟩, fun _ _ => Nat.zero_le _, ?_⟩
      intro p
      constructor
      · intro hp
        have he : p = [] := by simpa [SearchResult.empty] using hp
        subst p
        exact ⟨.done, rfl⟩
      · rintro ⟨ht, _⟩
        cases ht
        simp [SearchResult.empty]
    | cons v vs ih =>
      rw [naive]
      apply best_equiv (best_prepend ih (gapColumn, v))
      intro p
      constructor
      · rintro ⟨s, rfl, hs⟩
        exact Trace.right v hs
      · intro hs
        cases hs
        exact ⟨_, rfl, ‹Trace [] vs _›⟩
  | cons u us ih =>
    induction v with
    | nil =>
      rw [naive]
      apply best_equiv (best_prepend (ih []) (u, gapColumn))
      intro p
      constructor
      · rintro ⟨s, rfl, hs⟩
        exact Trace.left u hs
      · intro hs
        cases hs
        exact ⟨_, rfl, ‹Trace us [] _›⟩
    | cons v vs iv =>
      rw [naive]
      apply best_equiv (best_choose (best_prepend (ih vs) (u, v))
        (best_choose (best_prepend (ih (v :: vs)) (u, gapColumn)) (best_prepend iv (gapColumn, v))))
      intro p
      constructor
      · rintro (⟨s, rfl, h⟩ | ⟨s, rfl, h⟩ | ⟨s, rfl, h⟩)
        · exact .both u v h
        · exact .left u h
        · exact .right v h
      · intro h
        cases h with
        | left _ ht => exact Or.inr (Or.inl ⟨_, rfl, ht⟩)
        | right _ ht => exact Or.inr (Or.inr ⟨_, rfl, ht⟩)
        | both _ _ ht => exact Or.inl ⟨_, rfl, ht⟩

def initialTraceRow : Profile → List SearchResult
  | [] => [SearchResult.empty]
  | v :: vs =>
    let tail := initialTraceRow vs
    ((tail.headD SearchResult.empty).prepend (gapColumn, v)) :: tail

def extendTraceRow (u : Finset Symbol) : Profile → List SearchResult → List SearchResult
  | [], a :: _ => [a.prepend (u, gapColumn)]
  | v :: vs, a :: b :: rs =>
    let tail := extendTraceRow u vs (b :: rs)
    (((b.prepend (u, v)).choose
      ((a.prepend (u, gapColumn)).choose ((tail.headD SearchResult.empty).prepend (gapColumn, v))))) :: tail
  | _, _ => []

def traceTable : Profile → Profile → List SearchResult
  | [], v => initialTraceRow v
  | u :: us, v => extendTraceRow u v (traceTable us v)

private def expectedRow (u : Profile) : Profile → List SearchResult
  | [] => [naive u []]
  | v :: vs => naive u (v :: vs) :: expectedRow u vs

private theorem expected_head (u v : Profile) : (expectedRow u v).headD SearchResult.empty = naive u v := by
  cases v <;> rfl

private theorem firstRow_eq (v : Profile) : initialTraceRow v = expectedRow [] v := by
  induction v with
  | nil => simp [initialTraceRow, expectedRow, naive]
  | cons v vs ih =>
    simp only [initialTraceRow, ih, expected_head, expectedRow, naive]

private theorem nextRow_eq (u : Finset Symbol) (us v : Profile) :
    extendTraceRow u v (expectedRow us v) = expectedRow (u :: us) v := by
  induction v with
  | nil => simp [extendTraceRow, expectedRow, naive]
  | cons v vs ih =>
    cases vs with
    | nil =>
      simp only [expectedRow, extendTraceRow, List.headD_cons, naive]
    | cons w ws =>
      conv_lhs =>
        rw [expectedRow, show expectedRow us (w :: ws) = naive us (w :: ws) :: expectedRow us ws by rfl,
          extendTraceRow]
      rw [← expectedRow, ih]
      dsimp only
      rw [expected_head]
      conv_rhs => rw [expectedRow, naive]

private theorem table_eq (u v : Profile) : traceTable u v = expectedRow u v := by
  induction u with
  | nil => exact firstRow_eq v
  | cons u us ih => simp [traceTable, ih, nextRow_eq]

def search (u v : Profile) : SearchResult :=
  (traceTable u v).headD SearchResult.empty

private theorem search_best (u v : Profile) : Best (Trace u v ·) (search u v) := by
  rw [search, table_eq, expected_head]
  exact naive_best u v

theorem trace_exists (u v : Profile) : ∃ cols, Trace u v cols := by
  obtain ⟨p, hp⟩ := (search_best u v).inhabited
  exact ⟨p, ((search_best u v).mem p).mp hp |>.1⟩

theorem profileCost_search (u v : Profile) : profileCost u v = (search u v).cost := by
  let r := search u v
  have h := search_best u v
  obtain ⟨p, hp⟩ := h.inhabited
  have hpm := (h.mem p).mp hp
  apply le_antisymm
  · exact Nat.sInf_le ⟨p, hpm.1, hpm.2.symm⟩
  · exact le_csInf ⟨r.cost, ⟨p, hpm.1, hpm.2.symm⟩⟩
      (fun k ⟨p, hp, hk⟩ => hk.symm ▸ h.lower p hp)

theorem search_spec (u v : Profile) (cols : PairColumns) :
    cols ∈ (search u v).traces ↔ optimalTrace u v cols := by
  rw [(search_best u v).mem, optimalTrace, profileCost_search]

theorem profileCost_le_trace {u v : Profile} {cols : PairColumns} (h : Trace u v cols) :
    profileCost u v ≤ traceCost cols := by
  rw [profileCost_search]
  exact (search_best u v).lower _ h

theorem optimalTrace_exists (u v : Profile) : ∃ cols, optimalTrace u v cols := by
  obtain ⟨p, hp⟩ := (search_best u v).inhabited
  exact ⟨p, (search_spec u v p).mp hp⟩

end RootDependence
