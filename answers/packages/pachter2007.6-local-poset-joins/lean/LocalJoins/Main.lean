module

public import LocalJoins.Defs

@[expose] public section

set_option autoImplicit false

namespace LocalJoins

open scoped BigOperators

private theorem reach_append {V : Type*} {old : Arc V} {a b c : V}
    (hab : Reach old a b) (hbc : old b c) : Reach old a c :=
  Relation.ReflTransGen.tail hab hbc

private theorem reverse_weak {V : Type*} {old : Arc V} {a b : V}
    (h : Reach old b a) : WeakReach old a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ htail ih =>
      have one : WeakReach old _ _ := Relation.ReflTransGen.single (Or.inr htail)
      exact Relation.ReflTransGen.trans one ih

private theorem route_snoc {V : Type*} {old : Arc V} (route : List (V × V))
    {a b u v : V} (hab : Route old route a b) (hbu : Reach old b u) :
    Route old (route ++ [(u, v)]) a v := by
  induction route generalizing a with
  | nil => exact ⟨Relation.ReflTransGen.trans hab hbu, Relation.ReflTransGen.refl⟩
  | cons e rest ih => exact ⟨hab.1, ih hab.2⟩

private theorem route_tail {V : Type*} {old : Arc V} (route : List (V × V))
    {a b c : V} (hab : Route old route a b) (hbc : old b c) : Route old route a c := by
  induction route generalizing a with
  | nil => exact reach_append hab hbc
  | cons e rest ih => exact ⟨hab.1, ih hab.2⟩

private theorem route_reaches {V : Type*} {old : Arc V} {S : Set (V × V)}
    (route : List (V × V)) {a b : V} (hab : Route old route a b)
    (hEdges : ∀ e ∈ route, e ∈ S) :
    Reach (extend old S) a b := by
  have promote {x y : V} (h : Reach old x y) : Reach (extend old S) x y :=
    Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h
  induction route generalizing a with
  | nil => exact promote hab
  | cons e rest ih =>
    exact (Relation.ReflTransGen.tail (promote hab.1) (Or.inr (hEdges e List.mem_cons_self))).trans
      (ih hab.2 (fun e' he' => hEdges e' (List.mem_cons_of_mem _ he')))

private theorem nonempty_route_reaches {V : Type*} {old : Arc V} {S : Set (V × V)}
    (route : List (V × V)) {a b : V} (hNonempty : route ≠ [])
    (hab : Route old route a b) (hEdges : ∀ e ∈ route, e ∈ S) :
    StrictReach (extend old S) a b := by
  cases route with
  | nil => exact False.elim (hNonempty rfl)
  | cons e rest =>
    have step : StrictReach (extend old S) e.1 e.2 :=
      Relation.TransGen.single (Or.inr (hEdges e List.mem_cons_self))
    exact (Relation.TransGen.trans_right
      (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ hab.1) step).trans_left
      (route_reaches rest hab.2 (fun e' he' => hEdges e' (List.mem_cons_of_mem _ he')))

private theorem extended_path_routes {V : Type*} {old : Arc V} {S : Set (V × V)}
    {a b : V} (path : StrictReach (extend old S) a b) :
    StrictReach old a b ∨ ∃ route : List (V × V),
      route ≠ [] ∧ (∀ e ∈ route, e ∈ S) ∧ Route old route a b := by
  induction path with
  | single h =>
    rcases h with oldEdge | joinEdge
    · exact Or.inl (Relation.TransGen.single oldEdge)
    · exact Or.inr ⟨[(_, _)], by simp, by simpa using joinEdge,
        Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail b c _ h ih =>
    rcases ih with oldPath | ⟨route, hNon, hEdges, hroute⟩
    · rcases h with oldEdge | joinEdge
      · exact Or.inl (Relation.TransGen.tail oldPath oldEdge)
      · exact Or.inr ⟨[(b, c)], by simp, by simpa using joinEdge,
          Relation.TransGen.to_reflTransGen oldPath, Relation.ReflTransGen.refl⟩
    · rcases h with oldEdge | joinEdge
      · exact Or.inr ⟨route, hNon, hEdges, route_tail route hroute oldEdge⟩
      · refine Or.inr ⟨route ++ [(b, c)], by simp, ?_, route_snoc route hroute
          Relation.ReflTransGen.refl⟩
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hEdges e he
        · simpa using (show e = (b, c) by simpa using he).symm ▸ joinEdge


theorem oneJoinReachability {V : Type*} (old : Arc V) (tail head a b : V)
    (hDifferent : ¬ WeakReach old tail head) :
    StrictReach (addArc old tail head) a b ↔
      StrictReach old a b ∨ (Reach old a tail ∧ Reach old head b) := by
  have promote {x y : V} (h : Reach old x y) : Reach (addArc old tail head) x y :=
    Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h
  constructor
  · intro h
    induction h with
    | single edge =>
      rcases edge with edge | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.TransGen.single edge)
      · exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | tail _ edge ih =>
      rcases ih with hOld | ⟨left, right⟩
      · rcases edge with edge | ⟨rfl, rfl⟩
        · exact Or.inl (Relation.TransGen.tail hOld edge)
        · exact Or.inr ⟨Relation.TransGen.to_reflTransGen hOld, Relation.ReflTransGen.refl⟩
      · rcases edge with edge | ⟨rfl, rfl⟩
        · exact Or.inr ⟨left, reach_append right edge⟩
        · exact False.elim (hDifferent (reverse_weak right))
  · rintro (h | ⟨left, right⟩)
    · exact Relation.TransGen.mono (fun _ _ h => Or.inl h) _ _ h
    · exact (Relation.TransGen.trans_right (promote left)
        (Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩))).trans_left (promote right)

theorem singleJoinOrder {V R : Type*} (cols : Columns V R) (old : Arc V)
    (tail head : V) (hOrder : Ordered cols old) (hAcyclic : Acyclic old)
    (hDifferent : ¬ WeakReach old tail head) :
    (Acyclic (addArc old tail head) ∧ Ordered cols (addArc old tail head)) ↔
      CrossOK cols old tail head := by
  constructor
  · intro h a b r i j hl hr ha hb
    exact h.2 a b r i j ((oneJoinReachability old tail head a b hDifferent).mpr
      (Or.inr ⟨hl, hr⟩)) ha hb
  · intro h
    constructor
    · intro a cycle
      rcases (oneJoinReachability old tail head a a hDifferent).mp cycle with oldCycle | ⟨hl, hr⟩
      · exact hAcyclic a oldCycle
      · exact hDifferent (reverse_weak (Relation.ReflTransGen.trans hr hl))
    · intro a b r i j path ha hb
      rcases (oneJoinReachability old tail head a b hDifferent).mp path with hOld | ⟨hl, hr⟩
      · exact hOrder a b r i j hOld ha hb
      · exact h a b r i j hl hr ha hb

private theorem collapse_fiber {V : Type*} [DecidableEq V] {u v a b : V}
    (h : collapse u v a = collapse u v b) :
    a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp_all [collapse]

private abbrev Seam {V : Type*} (old : Arc V) (u v a b : V) :=
  (Reach old a u ∧ Reach old v b) ∨ (Reach old a v ∧ Reach old u b)

private theorem collapse_path {V : Type*} [DecidableEq V] {old : Arc V} {u v : V}
    (hAcyclic : Acyclic old) (huv : ¬ StrictReach old u v) (hvu : ¬ StrictReach old v u)
    {start finish : V} (path : StrictReach (collapsedArc old u v) start finish) :
    ∀ a b, collapse u v a = start → collapse u v b = finish →
      StrictReach old a b ∨ Seam old u v a b := by
  have extend (a x y b : V) (before : Reach old a x ∨ Seam old u v a x)
      (edge : old x y) (endpoints : collapse u v y = collapse u v b) :
      StrictReach old a b ∨ Seam old u v a b := by
    rcases collapse_fiber endpoints with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases before with h | ⟨left, right⟩ | ⟨left, right⟩
      · exact Or.inl (Relation.TransGen.trans_right h (Relation.TransGen.single edge))
      · exact Or.inr (Or.inl ⟨left, reach_append right edge⟩)
      · exact Or.inr (Or.inr ⟨left, reach_append right edge⟩)
    · rcases before with h | ⟨_, right⟩ | ⟨_, right⟩
      · exact Or.inr (Or.inl ⟨reach_append h edge, Relation.ReflTransGen.refl⟩)
      · exact False.elim (hvu (Relation.TransGen.tail' right edge))
      · exact False.elim (hAcyclic _ (Relation.TransGen.tail' right edge))
    · rcases before with h | ⟨_, right⟩ | ⟨_, right⟩
      · exact Or.inr (Or.inr ⟨reach_append h edge, Relation.ReflTransGen.refl⟩)
      · exact False.elim (hAcyclic _ (Relation.TransGen.tail' right edge))
      · exact False.elim (huv (Relation.TransGen.tail' right edge))
  induction path with
  | single arc =>
      obtain ⟨x, y, edge, hleft, hright⟩ := arc
      intro a b ha hb
      apply extend a x y b _ edge (hright.trans hb.symm)
      rcases collapse_fiber (ha.trans hleft.symm) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩)
      · exact Or.inr (Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩)
  | tail _ arc ih =>
      obtain ⟨x, y, edge, hleft, hright⟩ := arc
      intro a b ha hb
      apply extend a x y b _ edge (hright.trans hb.symm)
      exact (ih a x ha hleft).imp Relation.TransGen.to_reflTransGen id

private theorem collapse_cross_reaches {V : Type*} [DecidableEq V] {old : Arc V}
    (u v a entry exit b : V) (seam : collapse u v entry = collapse u v exit)
    (hleft : Reach old a entry) (hright : Reach old exit b)
    (nontrivial : a ≠ entry ∨ b ≠ exit) :
    StrictReach (collapsedArc old u v) (collapse u v a) (collapse u v b) := by
  have lifted {x y : V} (h : old x y) :
      collapsedArc old u v (collapse u v x) (collapse u v y) := ⟨x, y, h, rfl, rfl⟩
  have left : Reach (collapsedArc old u v) (collapse u v a) (collapse u v entry) :=
    Relation.ReflTransGen.lift (collapse u v) (fun _ _ h => lifted h) _ _ hleft
  have right : Reach (collapsedArc old u v) (collapse u v exit) (collapse u v b) :=
    Relation.ReflTransGen.lift (collapse u v) (fun _ _ h => lifted h) _ _ hright
  rcases nontrivial with hn | hn
  · have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp hleft).resolve_left
      (fun h => hn h.symm)
    exact (Relation.TransGen.lift (collapse u v) (fun _ _ h => lifted h) _ _ strict).trans_left
      (seam ▸ right)
  · have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp hright).resolve_left hn
    exact Relation.TransGen.trans_right (seam.symm ▸ left)
      (Relation.TransGen.lift (collapse u v) (fun _ _ h => lifted h) _ _ strict)

theorem mergeOrder {V R : Type*} [DecidableEq V] (cols : Columns V R)
    (old : Arc V) (u v : V) (hUnequal : u ≠ v)
    (hOrder : Ordered cols old) (hAcyclic : Acyclic old)
    (huv : ¬ StrictReach old u v) (hvu : ¬ StrictReach old v u)
    (hRows : ∀ r i j, cols u r i → cols v r j → False) :
    (Acyclic (collapsedArc old u v) ∧
      Ordered (collapsedCols cols u v) (collapsedArc old u v)) ↔
    (CrossOK cols old u v ∧ CrossOK cols old v u) := by

  have strict_of_reach {a b : V} (h : Reach old a b) (hn : a ≠ b) : StrictReach old a b :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp h).resolve_left (fun e => hn e.symm)
  have edge_repr {a b : V} (h : StrictReach (collapsedArc old u v) a b) :
      ∃ y, collapse u v y = b := by
    cases h with
    | single edge | tail _ edge =>
      obtain ⟨_, y, _, _, hy⟩ := edge
      exact ⟨y, hy⟩
  have eq : collapse u v u = collapse u v v := by simp [collapse, hUnequal]
  constructor
  · intro h
    constructor
    · intro a b r i j hl hr ha hb
      have nontrivial : a ≠ u ∨ b ≠ v := by
        by_contra! hn
        exact hRows r i j (hn.1 ▸ ha) (hn.2 ▸ hb)
      exact h.2 _ _ r i j (collapse_cross_reaches u v a u v b eq hl hr nontrivial)
        ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    · intro a b r i j hl hr ha hb
      have nontrivial : a ≠ v ∨ b ≠ u := by
        by_contra! hn
        exact hRows r j i (hn.2 ▸ hb) (hn.1 ▸ ha)
      exact h.2 _ _ r i j (collapse_cross_reaches u v a v u b eq.symm hl hr nontrivial)
        ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
  · intro h
    constructor
    · intro a path
      obtain ⟨x, hx⟩ := edge_repr path
      rcases collapse_path hAcyclic huv hvu path x x hx hx with oldCycle | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact hAcyclic x oldCycle
      · exact hvu (strict_of_reach (Relation.ReflTransGen.trans hr hl) (Ne.symm hUnequal))
      · exact huv (strict_of_reach (Relation.ReflTransGen.trans hr hl) hUnequal)
    · intro a b r i j hpath ha hb
      obtain ⟨x, hx, hcx⟩ := ha
      obtain ⟨y, hy, hcy⟩ := hb
      rcases collapse_path hAcyclic huv hvu hpath x y hx hy with oldPath | ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact hOrder x y r i j oldPath hcx hcy
      · exact h.1 x y r i j hl hr hcx hcy
      · exact h.2 x y r i j hl hr hcx hcy

theorem forestPrefixJoins {V K : Type*} (old : Arc V) (comp : V → K)
    (S T : Set (V × V)) (e : V × V)
    (hOld : ∀ a b, old a b → comp a = comp b)
    (hForest : ForestConnectors comp S) (hSubset : T ⊆ S)
    (he : e ∈ S) (hFresh : e ∉ T) :
    ¬ WeakReach (extend old T) e.1 e.2 := by
  let remainder : Arc K := fun a b => ∃ f ∈ S, f ≠ e ∧ comp f.1 = a ∧ comp f.2 = b
  have shift {a b : V} (h : WeakReach (extend old T) a b) :
      WeakReach remainder (comp a) (comp b) := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ edge ih =>
      rcases edge with (edge | edge) | (edge | edge)
      · simpa only [← hOld b c edge] using ih
      · exact Relation.ReflTransGen.tail ih (Or.inl ⟨(b, c), hSubset edge,
          fun heq => hFresh (heq ▸ edge), rfl, rfl⟩)
      · simpa only [hOld c b edge] using ih
      · exact Relation.ReflTransGen.tail ih (Or.inr ⟨(c, b), hSubset edge,
          fun heq => hFresh (heq ▸ edge), rfl, rfl⟩)
  exact fun h => hForest e he (shift h)

theorem forbiddenPaths {V R : Type*} (cols : Columns V R) (old : Arc V)
    (S : Set (V × V)) (hOld : Ordered cols old) (_hNew : Acyclic (extend old S)) :
    Ordered cols (extend old S) ↔
      ∀ route, route ≠ [] → (∀ e ∈ route, e ∈ S) → ¬ BadPath cols old route := by
  constructor
  · intro h route hNon hEdges
    rintro ⟨a, b, r, i, j, hab, ha, hb, hbad⟩
    have hij := h a b r i j (nonempty_route_reaches route hNon hab hEdges) ha hb
    exact Nat.not_lt_of_ge hbad hij
  · intro h a b r i j path ha hb
    rcases extended_path_routes path with oldPath | ⟨route, hNon, hEdges, hroute⟩
    · exact hOld a b r i j oldPath ha hb
    · exact lt_of_not_ge fun hbad => h route hNon hEdges ⟨a, b, r, i, j, hroute, ha, hb, hbad⟩

theorem packingLowerBound {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
    (paths : I → Finset E) (weight : E → ℚ) (mass : I → ℚ) (cut : Finset E)
    (_hWeight : ∀ e, 0 ≤ weight e) (hMass : ∀ i, 0 ≤ mass i)
    (hHits : ∀ i, ∃ e ∈ cut, e ∈ paths i)
    (hCapacity : ∀ e, (∑ i, if e ∈ paths i then mass i else 0) ≤ weight e) :
    (∑ i, mass i) ≤ ∑ e ∈ cut, weight e := by
  calc
    (∑ i, mass i) ≤ ∑ i, ∑ e ∈ cut, (if e ∈ paths i then mass i else 0) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨e, he, hpath⟩ := hHits i
      have hterm :
          (if e ∈ paths i then mass i else 0) ≤ ∑ e' ∈ cut, (if e' ∈ paths i then mass i else 0) :=
        Finset.single_le_sum (f := fun e' => if e' ∈ paths i then mass i else 0)
          (fun e' _ => by split <;> simp [hMass i]) he
      simpa [hpath] using hterm
    _ = ∑ e ∈ cut, ∑ i, (if e ∈ paths i then mass i else 0) := Finset.sum_comm
    _ ≤ ∑ e ∈ cut, weight e := Finset.sum_le_sum (fun e _ => hCapacity e)

theorem starAttachmentTruth {V C : Type*}
    (literals : C → Set (V × Bool)) (assignment : V → Bool) :
    (∃ chosen : C → V × Bool,
      (∀ c, chosen c ∈ literals c) ∧
      (∀ c, ¬ assignment (chosen c).1 = Bool.not (chosen c).2)) ↔
    ∀ c, ∃ p ∈ literals c, assignment p.1 = p.2 := by
  classical
  have eq_of_not (x y : Bool) : (¬ x = Bool.not y) ↔ x = y := by
    cases x <;> cases y <;> simp
  constructor
  · rintro ⟨chosen, hmem, hgood⟩ c
    exact ⟨chosen c, hmem c, (eq_of_not _ _).mp (hgood c)⟩
  · intro h
    choose choice hmem hall using h
    exact ⟨choice, hmem, fun c => (eq_of_not _ _).mpr (hall c)⟩

end LocalJoins
