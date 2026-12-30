module

public import SparseBirooted.SearchDefs
public import SparseBirooted.Incidence

@[expose] public section

namespace SparseBirooted

variable {α : Type}

theorem clade_pair (T : Tree α) (a b c d : α) (h : T.Clade a b c d) :
    T.Mem a ∧ T.Mem b := by
  induction T with
  | leaf v => exact ⟨h.1,h.2.1⟩
  | fork l r hl hr =>
    rcases h with h|h|h
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨Or.inl (hl h).1,Or.inl (hl h).2⟩
    · exact ⟨Or.inr (hr h).1,Or.inr (hr h).2⟩

private theorem partial_swap (l r : Tree α) (q : Quartet α) :
    Partial (.fork l r) q ↔ Partial (.fork r l) q := by
  have hm (a : α) : (Tree.fork l r).Mem a ↔ (Tree.fork r l).Mem a := or_comm
  have hc (a b c d : α) : (Tree.fork l r).Clade a b c d ↔ (Tree.fork r l).Clade a b c d := by
    simp only [Tree.Clade, or_comm (a := l.Mem _), or_comm (a := l.Clade ..)]
  simp only [Partial, TrivialOn, HasPair, hm, hc]

private theorem inherited (l r : Tree α) (a b c d : α)
    (hu : (Tree.fork l r).Unique) (h : (Tree.fork l r).Clade a b c d) :
    (¬ l.Mem c ∧ ¬ l.Mem d) ∨ (¬ l.Mem a ∧ ¬ l.Mem b) ∨ l.Clade a b c d := by
  rcases h with h|h|h
  · exact .inl ⟨fun hc => h.2.2.1 (.inl hc), fun hd => h.2.2.2 (.inl hd)⟩
  · exact .inr (.inr h)
  · have hp := clade_pair _ _ _ _ _ h
    exact .inr (.inl ⟨fun ha => hu.2.2 _ ha hp.1, fun hb => hu.2.2 _ hb hp.2⟩)

private theorem restrict_left (l r : Tree α) (q : Quartet α)
    (hu : (Tree.fork l r).Unique) (h : Partial (.fork l r) q) : Partial l q := by
  rcases h with h|h|h
  · left
    rcases h with ⟨a,b⟩|⟨c,d⟩|h
    · exact .inl ⟨fun ha => a (.inl ha), fun hb => b (.inl hb)⟩
    · exact .inr (.inl ⟨fun hc => c (.inl hc), fun hd => d (.inl hd)⟩)
    · right; right
      exact fun p => h (p.imp (fun h => ⟨.inl h.1,.inl h.2⟩) (fun h => ⟨.inl h.1,.inl h.2⟩))
  · exact (inherited l r _ _ _ _ hu h).elim (fun p => .inl (.inr (.inl p))) fun p =>
      p.elim (fun z => .inl (.inl z)) fun z => .inr (.inl z)
  · exact (inherited l r _ _ _ _ hu h).elim (fun p => .inl (.inl p)) fun p =>
      p.elim (fun z => .inl (.inr (.inl z))) fun z => .inr (.inr z)

private theorem some_clade (T : Tree α) (q : Quartet α) (h : Partial T q)
    (hp : HasPair (fun v => T.Mem v) q) :
    T.Clade q.a q.b q.c q.d ∨ T.Clade q.c q.d q.a q.b := by
  rcases h with h|h
  · rcases h with ⟨a,b⟩|⟨c,d⟩|h
    · have hcd := hp.resolve_left (fun hh => a hh.1)
      exact .inr (root_clade _ _ _ _ _ hcd.1 hcd.2 a b)
    · have hab := hp.resolve_right (fun hh => c hh.1)
      exact .inl (root_clade _ _ _ _ _ hab.1 hab.2 c d)
    · exact (h hp).elim
  · exact h

variable [DecidableEq α]

theorem mem_taxa (v : α) (T : Tree α) : v ∈ taxa T ↔ T.Mem v := by
  induction T with
  | leaf w => simp [taxa, Tree.Mem]
  | fork l r hl hr => simp [taxa, Tree.Mem, hl, hr]

/-- `lem:split` Partial display at a fork is local to its children and the induced split. -/
theorem partial_fork (l r : Tree α) (q : Quartet α) (hu : (Tree.fork l r).Unique) :
    Partial (.fork l r) q ↔ Partial l q ∧ Partial r q ∧ CompatibleSplit (taxa l) (taxa r) q := by
  simp only [CompatibleSplit, TrivialOn, HasPair, Finset.mem_union, mem_taxa]
  constructor
  · intro h
    have hswap : (Tree.fork r l).Unique :=
      ⟨hu.2.1, hu.1, fun a ha hb => hu.2.2 a hb ha⟩
    refine ⟨restrict_left l r q hu h, restrict_left r l q hswap ((partial_swap ..).mp h), ?_⟩
    rcases h with h|h|h
    · exact .inl h
    · rcases h with h|h|h
      · exact .inl (.inr (.inl ⟨h.2.2.1,h.2.2.2⟩))
      · exact .inr (.inl (.inl (clade_pair _ _ _ _ _ h)))
      · exact .inr (.inr (.inl (clade_pair _ _ _ _ _ h)))
    · rcases h with h|h|h
      · exact .inl (.inl ⟨h.2.2.1,h.2.2.2⟩)
      · exact .inr (.inl (.inr (clade_pair _ _ _ _ _ h)))
      · exact .inr (.inr (.inr (clade_pair _ _ _ _ _ h)))
  · rintro ⟨hl,hr,h|h|h⟩
    · exact .inl h
    · right
      exact (some_clade l q hl h).imp (fun a => .inr (.inl a)) (fun b => .inr (.inl b))
    · right
      exact (some_clade r q hr h).imp (fun a => .inr (.inr a)) (fun b => .inr (.inr b))

omit [DecidableEq α] in
/-- `lem:split` Partial display agrees with display when all quartet taxa occur. -/
theorem partial_display (T : Tree α) (q : Quartet α) (h : ∀ v, q.Uses v → T.Mem v) :
    Partial T q ↔ Displays T q := by
  have ha := h _ (.inl rfl)
  have hb := h _ (.inr (.inl rfl))
  have hc := h _ (.inr (.inr (.inl rfl)))
  have hd := h _ (.inr (.inr (.inr rfl)))
  exact ⟨fun p => ⟨ha,hb,hc,hd,some_clade T q p (.inl ⟨ha,hb⟩)⟩, fun d => .inr d.2.2.2.2⟩

omit [DecidableEq α] in
private theorem partial_leaf (v : α) (q : Quartet α) (h : q.Valid) : Partial (.leaf v) q := by
  left; right; right
  rintro (⟨a,b⟩|⟨c,d⟩)
  · exact h.1 (Eq.trans a (Eq.symm b))
  · exact h.2.2.2.2.2 (Eq.trans c (Eq.symm d))

private theorem taxa_pos (T : Tree α) : 0 < (taxa T).card := by
  induction T with
  | leaf a => simp [taxa]
  | fork l r hl _ =>
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hl
    exact Finset.card_pos.mpr ⟨v,Finset.mem_union.mpr (.inl hv)⟩

private theorem join_feasible (Q : List (Quartet α)) (A B : Finset α)
    (hl : Feasible Q A) (hr : Feasible Q B) (hd : Disjoint A B)
    (hs : ∀ q ∈ Q, CompatibleSplit A B q) : Feasible Q (A ∪ B) := by
  obtain ⟨l,hul,rfl,hql⟩ := hl
  obtain ⟨r,hur,rfl,hqr⟩ := hr
  have hu : (Tree.fork l r).Unique :=
    ⟨hul,hur, fun v a b => Finset.disjoint_left.mp hd ((mem_taxa ..).mpr a) ((mem_taxa ..).mpr b)⟩
  exact ⟨.fork l r,hu,rfl,fun q hq => (partial_fork l r q hu).mpr
    ⟨hql _ hq,hqr _ hq,hs _ hq⟩⟩

/-- `lem:split` Feasibility is equivalent to the singleton or split test. -/
theorem split_recurrence (Q : List (Quartet α)) (hv : ∀ q ∈ Q, q.Valid) (S : Finset α) :
    Feasible Q S ↔ S.card = 1 ∨ ∃ A ∈ S.powerset, 0 < A.card ∧ 0 < (S \ A).card ∧
      (∀ q ∈ Q, CompatibleSplit A (S \ A) q) ∧ Feasible Q A ∧ Feasible Q (S \ A) := by
  constructor
  · rintro ⟨T,hu,rfl,hq⟩
    cases T with
    | leaf v => exact .inl (by simp [taxa])
    | fork l r =>
      have hd : Disjoint (taxa l) (taxa r) := Finset.disjoint_left.mpr
        (fun v a b => hu.2.2 v ((mem_taxa ..).mp a) ((mem_taxa ..).mp b))
      right
      simp only [taxa]
      refine ⟨taxa l, Finset.mem_powerset.mpr Finset.subset_union_left, taxa_pos l, ?_⟩
      rw [Finset.union_sdiff_cancel_left hd]
      have f (q : Quartet α) (h : q ∈ Q) := (partial_fork l r q hu).mp (hq q h)
      exact ⟨taxa_pos r,fun q h => (f q h).2.2,⟨l,hu.1,rfl,fun q h => (f q h).1⟩,
        ⟨r,hu.2.1,rfl,fun q h => (f q h).2.1⟩⟩
  · rintro (hc|⟨A,ha,_,_,hs,hl,hr⟩)
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨.leaf v,trivial,rfl,fun q h => partial_leaf v q (hv q h)⟩
    · have hd : Disjoint A (S \ A) :=
        Finset.disjoint_left.mpr fun _ ht hw => (Finset.mem_sdiff.mp hw).2 ht
      have h := join_feasible Q A (S \ A) hl hr hd hs
      rwa [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp ha)] at h

/-- `thm:table` The recursive test detects feasibility at sufficient depth. -/
theorem search_correct (Q : List (Quartet α)) (hv : ∀ q ∈ Q, q.Valid)
    (depth : Nat) (S : Finset α) (hs : S.card ≤ depth) :
    search Q depth S = true ↔ Feasible Q S := by
  induction depth generalizing S with
  | zero =>
    constructor
    · simp [search]
    · rintro ⟨T,_,rfl,_⟩
      have := taxa_pos T
      omega
  | succ d ih =>
    have smaller (A : Finset α) (ha : A ∈ S.powerset)
        (hl : 0 < A.card) (hr : 0 < (S \ A).card) :
        A.card ≤ d ∧ (S \ A).card ≤ d := by
      have hd : Disjoint A (S \ A) :=
        Finset.disjoint_left.mpr fun _ ht hw => (Finset.mem_sdiff.mp hw).2 ht
      have ht := Finset.card_union_of_disjoint hd
      rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.mp ha)] at ht
      omega
    rw [search, decide_eq_true_eq, split_recurrence Q hv]
    apply or_congr_right
    constructor
    · rintro ⟨A,ha,hl,hr,ht,fl,fr⟩
      obtain ⟨l,r⟩ := smaller A ha hl hr
      exact ⟨A,ha,hl,hr,ht,(ih _ l).mp fl,(ih _ r).mp fr⟩
    · rintro ⟨A,ha,hl,hr,ht,fl,fr⟩
      obtain ⟨l,r⟩ := smaller A ha hl hr
      exact ⟨A,ha,hl,hr,ht,(ih _ l).mpr fl,(ih _ r).mpr fr⟩

/-- `lem:split` Full-set feasibility is equivalent to tree consistency. -/
theorem full_display (L : List α) (Q : List (Quartet α))
    (hl : ∀ q ∈ Q, ∀ v, q.Uses v → v ∈ L) :
    Feasible Q L.toFinset ↔ Consistent L Q := by
  constructor
  · rintro ⟨T,hu,hs,hq⟩
    have h (v : α) : T.Mem v ↔ v ∈ L := by rw [← mem_taxa,hs,List.mem_toFinset]
    exact ⟨T,hu,h,fun q hm => (partial_display T q
      (fun v hv => (h v).mpr (hl q hm v hv))).mp (hq _ hm)⟩
  · rintro ⟨T,hu,hs,hq⟩
    have he : taxa T = L.toFinset := by ext; simp [mem_taxa,hs]
    exact ⟨T,hu,he,fun q hm => .inr (hq _ hm).2.2.2.2⟩

/-- `thm:table` Recursive search on the reduced instance decides consistency. -/
theorem solve_iff (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : solve L Q x y = true ↔ Consistent L Q := by
  have hv : ∀ q ∈ core Q x y, q.Valid := fun q h => g.valid q (List.mem_filter.mp h).1
  unfold solve
  dsimp only
  rw [search_correct _ hv _ _ le_rfl, full_display _ _ (core_listed L Q x y g)]
  exact (kernel_iff L Q x y g).symm

end SparseBirooted
