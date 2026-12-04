module
public import TripletReflection.Frontier
@[expose] public section

namespace TripletReflection

/-- The reverse construction uses increasing vertex IDs and retains parallel arcs. -/
structure Construction where
  next : Nat
  slots : List Nat
  arcs : List (Nat × Nat)

def startConstruction (n : Nat) : Construction := ⟨n, List.range n, []⟩

def attach (g : Construction) (remove : Taxa) (children : List Nat) (incoming : Nat) :
    Construction :=
  ⟨g.next+1, removeAtIndices g.slots remove ++ List.replicate incoming g.next,
    g.arcs ++ children.map (g.next, ·)⟩

def constructionJoin (g : Construction) (i j : Nat) : Construction :=
  attach g {i,j} [g.slots[i]?.getD 0, g.slots[j]?.getD 0] 1

def constructionSplit (g : Construction) (i : Nat) : Construction :=
  attach g {i} [g.slots[i]?.getD 0] 2

def constructionStep (W : Nat) (g h : Construction) : Prop :=
  (∃ i j, i < j ∧ j < g.slots.length ∧ h = constructionJoin g i j) ∨
    (g.slots.length < W ∧ ∃ i < g.slots.length, h = constructionSplit g i)

def Ranked (g : Construction) : Prop :=
  (∀ v ∈ g.slots, v < g.next) ∧
    ∀ e ∈ g.arcs, e.2 < e.1 ∧ e.1 < g.next

private theorem remove_mem {slots : List Nat} {indices : Taxa} {v : Nat}
    (h : v ∈ removeAtIndices slots indices) : v ∈ slots := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp he).1

private theorem attach_ranked {g : Construction} {remove : Taxa} {children : List Nat} {n : Nat}
    (hr : Ranked g) (hc : ∀ v ∈ children, v ∈ g.slots) :
    Ranked (attach g remove children n) := by
  constructor
  · intro v hv
    obtain h | h := List.mem_append.mp hv
    · exact Nat.lt_succ_of_lt (hr.1 v (remove_mem h))
    · have he := (List.mem_replicate.mp h).2
      exact he.symm ▸ Nat.lt_succ_self g.next
  · intro e he
    obtain h | h := List.mem_append.mp he
    · exact ⟨(hr.2 e h).1, Nat.lt_succ_of_lt (hr.2 e h).2⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact ⟨hr.1 v (hc v hv), Nat.lt_succ_self _⟩

private theorem slot_lookup_mem (g : Construction) {i : Nat} (hi : i < g.slots.length) :
    g.slots[i]?.getD 0 ∈ g.slots := by
  rw [List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem constructionStep_ranked {W : Nat} {g h : Construction}
    (hg : Ranked g) (step : constructionStep W g h) :
    Ranked h := by
  obtain ⟨i,j,hij,hj,rfl⟩ | ⟨_,i,hi,rfl⟩ := step
  · apply attach_ranked hg
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain rfl | rfl := hv
    · exact slot_lookup_mem g (hij.trans hj)
    · exact slot_lookup_mem g hj
  · apply attach_ranked hg
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact slot_lookup_mem g hi

theorem construction_run_ranked {n W : Nat} {g : Construction}
    (run : Relation.ReflTransGen (constructionStep W) (startConstruction n) g) :
    Ranked g := by
  induction run with
  | refl => exact ⟨fun _ hv => List.mem_range.mp hv, fun _ hv => False.elim (List.not_mem_nil hv)⟩
  | tail _ step ih => exact constructionStep_ranked ih step

theorem constructionJoin_width (g : Construction) {i j : Nat}
    (hij : i < j) (hj : j < g.slots.length) :
    (constructionJoin g i j).slots.length = g.slots.length - 1 := by
  have hsub : ({i,j} : Taxa) ⊆ Finset.range g.slots.length := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    obtain rfl | rfl := hk
    · exact Finset.mem_range.mpr (hij.trans hj)
    · exact Finset.mem_range.mpr hj
  have hcard : ({i,j} : Taxa).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hij.ne), Finset.card_singleton]
  simp only [constructionJoin, attach, List.length_append, List.length_replicate,
    removeAtIndices_length _ _ hsub, hcard]
  omega

theorem constructionSplit_width (g : Construction) {i : Nat}
    (hi : i < g.slots.length) :
    (constructionSplit g i).slots.length = g.slots.length + 1 := by
  have hsub : ({i} : Taxa) ⊆ Finset.range g.slots.length := by simp [hi]
  simp only [constructionSplit, attach, List.length_append, List.length_replicate,
    removeAtIndices_length _ _ hsub, Finset.card_singleton]
  omega

theorem transition_lifts_to_construction {W : Nat} {s t : State} {g : Construction}
    (h : g.slots.length = s.width) (step : transition W s t) :
    ∃ g', constructionStep W g g' ∧ g'.slots.length = t.width := by
  obtain ⟨i,j,hij,hj,rfl⟩ | ⟨hs,i,hi,rfl⟩ := step
  · have hj' : j < g.slots.length := hj.trans_eq h.symm
    exact ⟨constructionJoin g i j, Or.inl ⟨i,j,hij,hj',rfl⟩,
      (constructionJoin_width g hij hj').trans (congrArg (· - 1) h)⟩
  · have hi' : i < g.slots.length := hi.trans_eq h.symm
    exact ⟨constructionSplit g i, Or.inr ⟨h ▸ hs,i,hi',rfl⟩,
      (constructionSplit_width g hi').trans (congrArg (· + 1) h)⟩

theorem accepting_construction {X : Taxa} {T : Profile} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s)
    (h : accepts X T s) :
    ∃ g, Relation.ReflTransGen (constructionStep W) (startConstruction X.card) g ∧
      g.slots.length = 1 ∧ Ranked g := by
  have lift : ∃ g, Relation.ReflTransGen (constructionStep W) (startConstruction X.card) g ∧
      g.slots.length = s.width := by
    clear h
    induction run with
    | refl => exact ⟨_, .refl, List.length_range⟩
    | tail _ edge ih =>
        obtain ⟨g, hg, hw⟩ := ih
        obtain ⟨g', hg', hw'⟩ := transition_lifts_to_construction hw edge
        exact ⟨g', hg.tail hg', hw'⟩
  obtain ⟨g, hg, hw⟩ := lift
  exact ⟨g,hg,hw.trans h.1,construction_run_ranked hg⟩

theorem decoded_arcs_acyclic {n W : Nat} {g : Construction}
    (run : Relation.ReflTransGen (constructionStep W) (startConstruction n) g) (v : Nat) :
    ¬ Relation.TransGen (fun a b => (a,b) ∈ g.arcs) v v := by
  have hr := construction_run_ranked run
  have decrease {a b : Nat} (path : Relation.TransGen (fun a b => (a,b) ∈ g.arcs) a b) :
      b < a := by
    induction path with
    | single edge => exact (hr.2 _ edge).1
    | tail _ edge ih => exact (hr.2 _ edge).1.trans ih
  exact fun cycle => (Nat.lt_irrefl v) (decrease cycle)

end TripletReflection
