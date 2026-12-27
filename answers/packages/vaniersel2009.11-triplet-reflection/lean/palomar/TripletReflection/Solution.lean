module
public import Mathlib

@[expose] public section

namespace TripletReflection

abbrev Taxa := Finset Nat
abbrev Arcs := Finset (Nat × Nat)
abbrev Triplet := Taxa × Nat
abbrev Profile := Finset Triplet

def WellFormed (X : Taxa) (T : Profile) : Prop :=
  ∀ t ∈ T, t.1 ⊆ X ∧ t.1.card = 3 ∧ t.2 ∈ t.1

def restrict (T : Profile) (B : Taxa) : Profile := T.filter (fun t => t.1 ⊆ B)

def connectedOn (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ E u v) a b

def uncut (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  S.Nonempty ∧ connectedOn E S ∧ ∀ x ∈ S, connectedOn E (S.erase x)

structure Network where
  vertices : Taxa
  arcs : Arcs
  root : Nat
  leaf : Nat → Nat

def parents (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.2 = v)).image Prod.fst
def children (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.1 = v)).image Prod.snd

def Network.legal (N : Network) (X : Taxa) : Prop :=
  X.Nonempty ∧ N.root ∈ N.vertices ∧ X.image N.leaf ⊆ N.vertices ∧
  Set.InjOn N.leaf (X : Set Nat) ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∃ r : Nat → Nat, ∀ e ∈ N.arcs, r e.1 < r e.2) ∧
  ∀ v ∈ N.vertices,
    let deg := ((parents N.arcs v).card, (children N.arcs v).card)
    if v = N.root then deg = (0, if X.card = 1 then 0 else 2) ∧
      (v ∈ X.image N.leaf ↔ X.card = 1)
    else if v ∈ X.image N.leaf then deg = (1,0)
    else deg = (1,2) ∨ deg = (2,1)

def Network.levelAtMost (N : Network) (k : Nat) : Prop :=
  ∀ B ⊆ N.vertices, 3 ≤ B.card →
    uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B →
    (B.filter (fun v => (parents N.arcs v).card = 2)).card ≤ k

def Network.switch (N : Network) (F : Arcs) : Prop :=
  F ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (parents F v).card = 1

def reachable (F : Arcs) := Relation.ReflTransGen (fun u v : Nat => (u,v) ∈ F)

def Network.displays (N : Network) (t : Triplet) : Prop :=
  ∃ F, N.switch F ∧ ∃ v ∈ N.vertices, ¬ reachable F v (N.leaf t.2) ∧
    ∀ x ∈ t.1, x ≠ t.2 → reachable F v (N.leaf x)

def Network.support (N : Network) (B : Taxa) : Prop :=
  uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B

def Network.blob (N : Network) (B : Taxa) : Prop :=
  B ⊆ N.vertices ∧ 3 ≤ B.card ∧ N.support B ∧
  ∀ C ⊆ N.vertices, B ⊆ C → N.support C → C = B

def Reduced (N : Network) : Prop :=
  ∀ B, N.blob B → 3 ≤ (N.arcs.filter (fun e => e.1 ∈ B ∧ e.2 ∉ B)).card

noncomputable def displayed (X : Taxa) (N : Network) : Profile := by
  classical
  exact (X.powersetCard 3 ×ˢ X).filter (fun t => t.2 ∈ t.1 ∧ N.displays t)

def Reflect (X : Taxa) (T : Profile) : Prop :=
  ∃ N : Network, N.legal X ∧ displayed X N = T

def complete (X : Taxa) (T : Profile) : Prop :=
  WellFormed X T ∧ ∀ q ∈ X.powersetCard 3, ∃ x ∈ q, (q,x) ∈ T

def options (T : Profile) (q : Taxa) : Taxa := q.filter (fun x => (q,x) ∈ T)
def ambiguous (X : Taxa) (T : Profile) : Finset Taxa :=
  (X.powersetCard 3).filter (fun q => 2 ≤ (options T q).card)

def bound (X : Taxa) (T : Profile) : Nat :=
  X.card + 3*(T.card - (X.card.choose 3))

def stateBound (X : Taxa) (T : Profile) : Nat :=
  let W := bound X T
  (W+1)*2^((X.card.choose 3)*(11*(W+1))^3)

structure State where
  width : Nat
  rows : Taxa → Finset (List Nat)

def bitFor (q : Taxa) (x : Nat) : Nat :=
  if x ∈ q then 2^((q.sort (· ≤ ·)).idxOf x) else 0

def initial (X : Taxa) : State :=
  ⟨X.card, fun q => { (X.sort (· ≤ ·)).map (bitFor q) }⟩

def joined (a b : Nat) : Nat :=
  if a = 0 then b else if b = 0 then a else
  if a ||| b = 7 then 8 + Nat.log2 (if a = 1 ∨ a = 2 ∨ a = 4 then a else b)
  else a ||| b

def removeAtIndices (row : List Nat) (indices : Taxa) : List Nat :=
  (row.zipIdx.filter (fun e => decide (e.2 ∉ indices))).map Prod.fst

def join (s : State) (i j : Nat) : State :=
  ⟨s.width-1, fun q => (s.rows q).image (fun row =>
    removeAtIndices row {i,j} ++ [joined (row[i]?.getD 0) (row[j]?.getD 0)])⟩

def split (s : State) (i : Nat) : State :=
  ⟨s.width+1, fun q => (s.rows q).biUnion (fun row =>
    let keep := removeAtIndices row {i}
    let a := row[i]?.getD 0
    {keep ++ [a,0], keep ++ [0,a]})⟩

def transition (W : Nat) (s t : State) : Prop :=
  (∃ i j : Nat, i < j ∧ j < s.width ∧ t = join s i j) ∨
  (s.width < W ∧ ∃ i < s.width, t = split s i)

def accepts (X : Taxa) (T : Profile) (s : State) : Prop :=
  s.width = 1 ∧ ∀ q ∈ X.powersetCard 3, ∀ x ∈ q,
    ((q,x) ∈ T ↔ [8+(q.sort (· ≤ ·)).idxOf x] ∈ s.rows q)

def cold (X : Taxa) (T : Profile) (d : Nat) : Prop :=
  d ∈ X ∧ ∀ q ∈ ambiguous X T, d ∉ q

def earlier (groups : List Taxa) (x : Nat) : Nat :=
  groups.findIdx (fun B => decide (x ∈ B))

def forced (groups : List Taxa) (q : Taxa) (x : Nat) : Prop :=
  ∃ y ∈ q, ∃ z ∈ q, y ≠ z ∧ x ≠ y ∧ x ≠ z ∧
    let a := earlier groups x
    let b := earlier groups y
    let c := earlier groups z
    (b = c ∧ a ≠ b) ∨ (a < b ∧ a < c)

def scaffold (X : Taxa) (T : Profile) (d : Nat) (groups : List Taxa) : Prop :=
  cold X T d ∧ groups.Pairwise Disjoint ∧ (∀ B ∈ groups, B.Nonempty) ∧
    groups.foldr (· ∪ ·) ∅ = X.erase d ∧
    ∀ q ∈ X.powersetCard 3, (∀ B ∈ groups, ¬ q ⊆ B) →
      ∀ x ∈ q, ((q,x) ∈ T ↔ forced groups q x)

def simplifyForest (T : Profile) (A B : List Taxa) : Prop :=
  ∃ left right : List Taxa, ∃ G : Taxa, A = left ++ [G] ++ right ∧
    ((G.card ≤ 2 ∧ B = left ++ right) ∨
     (∃ d groups, scaffold G (restrict T G) d groups ∧ B = left ++ groups ++ right))


theorem displayed_wellFormed (X : Taxa) (N : Network) :
    WellFormed X (displayed X N) := by
  classical
  intro t ht
  unfold displayed at ht
  obtain ⟨hprod, hlast⟩ := Finset.mem_filter.mp ht
  obtain ⟨hcell, _⟩ := Finset.mem_product.mp hprod
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hcell
  exact ⟨hsub, hcard, hlast.1⟩

theorem complete_restrict {X B : Taxa} {T : Profile}
    (hc : complete X T) (hB : B ⊆ X) :
    complete B (restrict T B) := by
  constructor
  · intro t ht
    obtain ⟨hT, hsub⟩ := Finset.mem_filter.mp ht
    exact ⟨hsub, (hc.1 t hT).2⟩
  · intro q hq
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hq
    have hx : q ∈ X.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hsub.trans hB, hcard⟩
    obtain ⟨a, ha, hT⟩ := hc.2 q hx
    exact ⟨a, ha, Finset.mem_filter.mpr ⟨hT, hsub⟩⟩

theorem restricted_options {T : Profile} {q B : Taxa} (h : q ⊆ B) :
    options (restrict T B) q = options T q := by
  ext x
  simp [options, restrict, h]

theorem ambiguous_restrict_subset {X B : Taxa} {T : Profile} (hB : B ⊆ X) :
    ambiguous B (restrict T B) ⊆ ambiguous X T := by
  intro q hq
  obtain ⟨hcell, hops⟩ := Finset.mem_filter.mp hq
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hcell
  rw [restricted_options hsub] at hops
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans hB, hcard⟩, hops⟩

theorem cold_restrict {X B : Taxa} {T : Profile} {d : Nat}
    (hB : B ⊆ X) (hd : d ∈ B) (h : cold X T d) :
    cold B (restrict T B) d :=
  ⟨hd, fun q hq => h.2 q (ambiguous_restrict_subset hB hq)⟩

/-- Every live row has one token per open slot. -/
def RowWidth (s : State) : Prop :=
  ∀ q row, row ∈ s.rows q → row.length = s.width

theorem initial_rowWidth (X : Taxa) : RowWidth (initial X) := by
  intro q row hrow
  have hr : row = (X.sort (· ≤ ·)).map (bitFor q) := Finset.mem_singleton.mp hrow
  simp [initial, hr]

theorem removeAtIndices_length (row : List Nat) (indices : Taxa)
    (h : indices ⊆ Finset.range row.length) :
    (removeAtIndices row indices).length = row.length - indices.card := by
  let kept := (List.range row.length).filter (fun i => decide (i ∉ indices))
  have hk : kept.toFinset = Finset.range row.length \ indices := by
    ext i
    simp [kept]
  have hlen : kept.length = row.length - indices.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), hk,
      Finset.card_sdiff_of_subset h, Finset.card_range]
  have heq : kept = ((row.zipIdx.filter (fun e => decide (e.2 ∉ indices))).map Prod.snd) := by
    unfold kept
    rw [List.range_eq_range', ← List.zipIdx_map_snd, List.filter_map]
    rfl
  simpa [heq, removeAtIndices] using hlen

theorem join_rowWidth {s : State} {i j : Nat}
    (hs : RowWidth s) (hij : i < j) (hj : j < s.width) :
    RowWidth (join s i j) := by
  intro q next hnext
  obtain ⟨row, hrow, rfl⟩ := Finset.mem_image.mp hnext
  have hlen := hs q row hrow
  have hind : ({i,j} : Taxa) ⊆ Finset.range row.length := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    obtain rfl | rfl := hk
    · exact Finset.mem_range.mpr ((hij.trans hj).trans_eq hlen.symm)
    · exact Finset.mem_range.mpr (hj.trans_eq hlen.symm)
  have hcard : ({i,j} : Taxa).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hij.ne), Finset.card_singleton]
  simp only [join, List.length_append, List.length_singleton, removeAtIndices_length row _ hind,
    hlen, hcard]
  omega

theorem split_rowWidth {s : State} {i : Nat}
    (hs : RowWidth s) (hi : i < s.width) :
    RowWidth (split s i) := by
  intro q next hnext
  obtain ⟨row, hrow, hnext⟩ := Finset.mem_biUnion.mp hnext
  have hlen := hs q row hrow
  have hind : ({i} : Taxa) ⊆ Finset.range row.length := by
    simp [hlen, hi]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnext
  obtain rfl | rfl := hnext
  all_goals
    simp only [split, List.length_append, List.length_cons, List.length_nil,
      removeAtIndices_length row _ hind, Finset.card_singleton, hlen]
    omega

theorem split_row_iff (s : State) (i : Nat) (q : Taxa) (next : List Nat) :
    next ∈ (split s i).rows q ↔
      ∃ row ∈ s.rows q,
        next = removeAtIndices row {i} ++ [row[i]?.getD 0, 0] ∨
        next = removeAtIndices row {i} ++ [0, row[i]?.getD 0] := by
  simp [split, Finset.mem_biUnion]

theorem join_row_iff (s : State) (i j : Nat) (q : Taxa) (next : List Nat) :
    next ∈ (join s i j).rows q ↔
      ∃ row ∈ s.rows q, next = removeAtIndices row {i, j} ++
        [joined (row[i]?.getD 0) (row[j]?.getD 0)] := by
  simp only [join, Finset.mem_image]
  constructor <;> rintro ⟨row, hr, h⟩ <;> exact ⟨row, hr, h.symm⟩

theorem joined_zero_left (b : Nat) : joined 0 b = b := by
  simp [joined]

theorem joined_zero_right (a : Nat) : joined a 0 = a := by
  by_cases h : a = 0 <;> simp [joined, h]

theorem joined_complete_fragment :
    joined 1 6 = 8 ∧ joined 6 1 = 8 ∧
    joined 2 5 = 9 ∧ joined 5 2 = 9 ∧
    joined 4 3 = 10 ∧ joined 3 4 = 10 := by
  decide

theorem transition_rowWidth {W : Nat} {s t : State}
    (hs : RowWidth s) (step : transition W s t) : RowWidth t := by
  obtain ⟨i, j, hij, hjs, rfl⟩ | ⟨_, i, hi, rfl⟩ := step
  · exact join_rowWidth hs hij hjs
  · exact split_rowWidth hs hi

theorem reachable_rowWidth {X : Taxa} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s) :
    RowWidth s := by
  induction run with
  | refl => exact initial_rowWidth X
  | tail _ step ih => exact transition_rowWidth ih step

theorem accepted_row_singleton {X : Taxa} {T : Profile} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s)
    (h : accepts X T s) (q : Taxa) (row : List Nat) (hr : row ∈ s.rows q) :
    ∃ a, row = [a] := by
  have hlen := (reachable_rowWidth run q row hr).trans h.1
  exact List.length_eq_one_iff.mp hlen

/-- The exact outgroup profile reported by the final rows. -/
@[expose] def decoded (X : Taxa) (s : State) : Profile :=
  (X.powersetCard 3 ×ˢ X).filter fun t =>
    t.2 ∈ t.1 ∧ [8 + (t.1.sort (· ≤ ·)).idxOf t.2] ∈ s.rows t.1

theorem accepts_iff_decoded {X : Taxa} {T : Profile} {s : State}
    (hT : WellFormed X T) : accepts X T s ↔ s.width = 1 ∧ decoded X s = T := by
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, ?_⟩
    ext t
    constructor
    · intro ht
      obtain ⟨hprod, hx, hrow⟩ := Finset.mem_filter.mp ht
      exact (h t.1 (Finset.mem_product.mp hprod).1 t.2 hx).mpr hrow
    · intro ht
      obtain ⟨hs, hc, hx⟩ := hT t ht
      have hcell := Finset.mem_powersetCard.mpr ⟨hs, hc⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hcell, hs hx⟩, hx, (h t.1 hcell t.2 hx).mp ht⟩
  · rintro ⟨hw, heq⟩
    refine ⟨hw, fun q hq x hx => ?_⟩
    have hsub := (Finset.mem_powersetCard.mp hq).1
    rw [← heq]
    simp only [decoded, Finset.mem_filter, Finset.mem_product, hq, hsub hx, hx, true_and]

theorem width_preserved {W : Nat} {s t : State}
    (hs : s.width ≤ W) (step : transition W s t) : t.width ≤ W := by
  obtain ⟨i, j, hij, hjs, rfl⟩ | ⟨h, i, hi, rfl⟩ := step
  · exact (Nat.sub_le _ _).trans hs
  · exact h

theorem reachable_width {X : Taxa} {W : Nat} {s : State}
    (hW : X.card ≤ W)
    (run : Relation.ReflTransGen (transition W) (initial X) s) :
    s.width ≤ W := by
  induction run with
  | refl => exact hW
  | tail _ step ih => exact width_preserved ih step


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


/-- Taxa belonging to any cell with more than one allowed outgroup. -/
@[expose] def ambiguousTaxa (X : Taxa) (T : Profile) : Taxa :=
  (ambiguous X T).biUnion id

theorem ambiguousTaxa_card (X : Taxa) (T : Profile) :
    (ambiguousTaxa X T).card ≤ 3 * (ambiguous X T).card := by
  unfold ambiguousTaxa
  calc
    ((ambiguous X T).biUnion id).card ≤ ∑ q ∈ ambiguous X T, (id q).card :=
      Finset.card_biUnion_le
    _ = ∑ _q ∈ ambiguous X T, (3 : Nat) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hq).1).2
    _ = _ := by simp [Nat.mul_comm]

theorem anchor_free_core_subset {X B : Taxa} {T : Profile}
    (hsub : B ⊆ X)
    (hfree : ∀ d ∈ B, ¬ cold B (restrict T B) d) :
    B ⊆ ambiguousTaxa X T := by
  classical
  intro d hd
  by_contra hout
  apply hfree d hd
  refine ⟨hd, fun q hq hmem => hout ?_⟩
  exact Finset.mem_biUnion.mpr ⟨q, ambiguous_restrict_subset hsub hq, hmem⟩

private theorem mem_forest_union (x : Nat) (forest : List Taxa) :
    x ∈ forest.foldr (fun (A B : Finset Nat) => A ∪ B) ∅ ↔ ∃ C ∈ forest, x ∈ C := by
  induction forest with
  | nil => simp
  | cons C forest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hC | ⟨B, hB, hx⟩)
      · exact ⟨C, Or.inl rfl, hC⟩
      · exact ⟨B, Or.inr hB, hx⟩
    · rintro ⟨B, rfl | hB, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨B, hB, hx⟩

theorem card_disjoint_forest (forest : List Taxa) (hdisj : forest.Pairwise Disjoint) :
    (forest.foldr (fun (A B : Finset Nat) => A ∪ B) ∅).card = (forest.map Finset.card).sum := by
  induction forest with
  | nil => simp
  | cons B forest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hdisj
    have hds : Disjoint B (forest.foldr (fun (A B : Finset Nat) => A ∪ B) ∅) := by
      apply Finset.disjoint_left.mpr
      intro x hx hf
      have hm := (mem_forest_union x forest).mp hf
      obtain ⟨C, hC, hxC⟩ := hm
      exact Finset.disjoint_left.mp (hhead C hC) hx hxC
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hds,
      ih htail]

theorem core_forest_card {X : Taxa} {T : Profile} (forest : List Taxa)
    (hdisj : forest.Pairwise Disjoint) (hsub : ∀ B ∈ forest, B ⊆ X)
    (hfree : ∀ B ∈ forest, ∀ d ∈ B, ¬ cold B (restrict T B) d) :
    (forest.map Finset.card).sum ≤ 3 * (ambiguous X T).card := by
  rw [← card_disjoint_forest forest hdisj]
  refine (Finset.card_le_card ?_).trans (ambiguousTaxa_card X T)
  induction forest with
  | nil => simp
  | cons B forest ih =>
    refine Finset.union_subset
      (anchor_free_core_subset (hsub B List.mem_cons_self) (hfree B List.mem_cons_self))
      (ih ?_ ?_ ?_)
    · exact (List.pairwise_cons.mp hdisj).2
    · intro C hC
      exact hsub C (List.mem_cons_of_mem _ hC)
    · intro C hC
      exact hfree C (List.mem_cons_of_mem _ hC)

theorem scaffold_card {X : Taxa} {T : Profile} {d : Nat} {groups : List Taxa}
    (h : scaffold X T d groups) : (groups.map Finset.card).sum + 1 = X.card := by
  rw [← card_disjoint_forest groups h.2.1, h.2.2.2.1]
  exact Finset.card_erase_add_one h.1.1

theorem simplifyForest_decreases {T : Profile} {A B : List Taxa}
    (h : simplifyForest T A B) :
    (B.map Finset.card).sum < (A.map Finset.card).sum ∨
      ((B.map Finset.card).sum = (A.map Finset.card).sum ∧ B.length < A.length) := by
  obtain ⟨l, r, G, rfl, h⟩ := h
  obtain ⟨_, rfl⟩ | ⟨d, groups, hs, rfl⟩ := h
  · by_cases hG : G.card = 0
    · right
      simp [hG, Nat.add_assoc]
    · left
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
  · left
    have hc := scaffold_card hs
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

theorem profile_card_as_cell_sum {X : Taxa} {T : Profile} (hT : WellFormed X T) :
    T.card = ∑ q ∈ X.powersetCard 3, (options T q).card := by
  have hf : T.filter (fun t => t.1 ∈ X.powersetCard 3) = T := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    exact Finset.mem_powersetCard.mpr ⟨(hT t ht).1, (hT t ht).2.1⟩
  calc
    T.card = (T.filter (fun t => t.1 ∈ X.powersetCard 3)).card := by rw [hf]
    _ = ∑ q ∈ X.powersetCard 3, (T.filter (fun t => t.1 = q)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter T (X.powersetCard 3) Prod.fst).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      have heq : T.filter (fun t => t.1 = q) = (options T q).image (fun x => (q,x)) := by
        ext t
        obtain ⟨p,x⟩ := t
        constructor
        · intro ht
          obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨(hT (p,x) hm).2.2, hm⟩, rfl⟩
        · intro ht
          obtain ⟨v,hv,hpair⟩ := Finset.mem_image.mp ht
          cases hpair
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ hev => congrArg Prod.snd hev)]

theorem width_parameter_bound {X : Taxa} {T : Profile} (hT : WellFormed X T) :
    bound X T ≤ X.card + 6 * (ambiguous X T).card := by
  have hsum : T.card ≤ X.card.choose 3 + 2 * (ambiguous X T).card := by
    rw [profile_card_as_cell_sum hT]
    calc
      (∑ q ∈ X.powersetCard 3, (options T q).card) ≤
          ∑ q ∈ X.powersetCard 3, (1 + if 2 ≤ (options T q).card then 2 else 0) := by
        apply Finset.sum_le_sum
        intro q hq
        have hsize : (options T q).card ≤ 3 :=
          (Finset.card_filter_le ..).trans (Finset.mem_powersetCard.mp hq).2.le
        split_ifs <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite]
        simp [ambiguous, Nat.mul_comm]
  unfold bound
  omega

theorem anchor_free_width {X : Taxa} {T : Profile} (hT : WellFormed X T)
    (hfree : ∀ d ∈ X, ¬ cold X T d) :
    bound X T ≤ 9 * (ambiguous X T).card := by
  have hc : X.card ≤ 3 * (ambiguous X T).card := by
    refine (Finset.card_le_card (anchor_free_core_subset (Finset.Subset.refl X) ?_)).trans
      (ambiguousTaxa_card X T)
    intro d hd
    have hr : restrict T X = T := by
      exact Finset.filter_eq_self.mpr fun t ht => (hT t ht).1
    rw [hr]
    exact hfree d hd
  have hw := width_parameter_bound hT
  omega

end TripletReflection
