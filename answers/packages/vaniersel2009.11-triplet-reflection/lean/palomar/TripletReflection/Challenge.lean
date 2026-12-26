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
  sorry

theorem complete_restrict {X B : Taxa} {T : Profile}
    (hc : complete X T) (hB : B ⊆ X) :
    complete B (restrict T B) := by
  sorry

theorem restricted_options {T : Profile} {q B : Taxa} (h : q ⊆ B) :
    options (restrict T B) q = options T q := by
  sorry

theorem ambiguous_restrict_subset {X B : Taxa} {T : Profile} (hB : B ⊆ X) :
    ambiguous B (restrict T B) ⊆ ambiguous X T := by
  sorry

theorem cold_restrict {X B : Taxa} {T : Profile} {d : Nat}
    (hB : B ⊆ X) (hd : d ∈ B) (h : cold X T d) :
    cold B (restrict T B) d := by
  sorry

def RowWidth (s : State) : Prop :=
  ∀ q row, row ∈ s.rows q → row.length = s.width

theorem initial_rowWidth (X : Taxa) : RowWidth (initial X) := by
  sorry

theorem removeAtIndices_length (row : List Nat) (indices : Taxa)
    (h : indices ⊆ Finset.range row.length) :
    (removeAtIndices row indices).length = row.length - indices.card := by
  sorry

theorem join_rowWidth {s : State} {i j : Nat}
    (hs : RowWidth s) (hij : i < j) (hj : j < s.width) :
    RowWidth (join s i j) := by
  sorry

theorem split_rowWidth {s : State} {i : Nat}
    (hs : RowWidth s) (hi : i < s.width) :
    RowWidth (split s i) := by
  sorry

theorem split_row_iff (s : State) (i : Nat) (q : Taxa) (next : List Nat) :
    next ∈ (split s i).rows q ↔
      ∃ row ∈ s.rows q,
        next = removeAtIndices row {i} ++ [row[i]?.getD 0, 0] ∨
        next = removeAtIndices row {i} ++ [0, row[i]?.getD 0] := by
  sorry

theorem join_row_iff (s : State) (i j : Nat) (q : Taxa) (next : List Nat) :
    next ∈ (join s i j).rows q ↔
      ∃ row ∈ s.rows q, next = removeAtIndices row {i, j} ++
        [joined (row[i]?.getD 0) (row[j]?.getD 0)] := by
  sorry

theorem joined_zero_left (b : Nat) : joined 0 b = b := by
  sorry

theorem joined_zero_right (a : Nat) : joined a 0 = a := by
  sorry

theorem joined_complete_fragment :
    joined 1 6 = 8 ∧ joined 6 1 = 8 ∧
    joined 2 5 = 9 ∧ joined 5 2 = 9 ∧
    joined 4 3 = 10 ∧ joined 3 4 = 10 := by
  sorry

theorem transition_rowWidth {W : Nat} {s t : State}
    (hs : RowWidth s) (step : transition W s t) : RowWidth t := by
  sorry

theorem reachable_rowWidth {X : Taxa} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s) :
    RowWidth s := by
  sorry

theorem accepted_row_singleton {X : Taxa} {T : Profile} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s)
    (h : accepts X T s) (q : Taxa) (row : List Nat) (hr : row ∈ s.rows q) :
    ∃ a, row = [a] := by
  sorry

@[expose] def decoded (X : Taxa) (s : State) : Profile :=
  (X.powersetCard 3 ×ˢ X).filter fun t =>
    t.2 ∈ t.1 ∧ [8 + (t.1.sort (· ≤ ·)).idxOf t.2] ∈ s.rows t.1

theorem accepts_iff_decoded {X : Taxa} {T : Profile} {s : State}
    (hT : WellFormed X T) : accepts X T s ↔ s.width = 1 ∧ decoded X s = T := by
  sorry

theorem width_preserved {W : Nat} {s t : State}
    (hs : s.width ≤ W) (step : transition W s t) : t.width ≤ W := by
  sorry

theorem reachable_width {X : Taxa} {W : Nat} {s : State}
    (hW : X.card ≤ W)
    (run : Relation.ReflTransGen (transition W) (initial X) s) :
    s.width ≤ W := by
  sorry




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

theorem constructionStep_ranked {W : Nat} {g h : Construction}
    (hg : Ranked g) (step : constructionStep W g h) :
    Ranked h := by
  sorry

theorem construction_run_ranked {n W : Nat} {g : Construction}
    (run : Relation.ReflTransGen (constructionStep W) (startConstruction n) g) :
    Ranked g := by
  sorry

theorem constructionJoin_width (g : Construction) {i j : Nat}
    (hij : i < j) (hj : j < g.slots.length) :
    (constructionJoin g i j).slots.length = g.slots.length - 1 := by
  sorry

theorem constructionSplit_width (g : Construction) {i : Nat}
    (hi : i < g.slots.length) :
    (constructionSplit g i).slots.length = g.slots.length + 1 := by
  sorry

theorem transition_lifts_to_construction {W : Nat} {s t : State} {g : Construction}
    (h : g.slots.length = s.width) (step : transition W s t) :
    ∃ g', constructionStep W g g' ∧ g'.slots.length = t.width := by
  sorry

theorem accepting_construction {X : Taxa} {T : Profile} {W : Nat} {s : State}
    (run : Relation.ReflTransGen (transition W) (initial X) s)
    (h : accepts X T s) :
    ∃ g, Relation.ReflTransGen (constructionStep W) (startConstruction X.card) g ∧
      g.slots.length = 1 ∧ Ranked g := by
  sorry

theorem decoded_arcs_acyclic {n W : Nat} {g : Construction}
    (run : Relation.ReflTransGen (constructionStep W) (startConstruction n) g) (v : Nat) :
    ¬ Relation.TransGen (fun a b => (a,b) ∈ g.arcs) v v := by
  sorry




@[expose] def ambiguousTaxa (X : Taxa) (T : Profile) : Taxa :=
  (ambiguous X T).biUnion id

theorem ambiguousTaxa_card (X : Taxa) (T : Profile) :
    (ambiguousTaxa X T).card ≤ 3 * (ambiguous X T).card := by
  sorry

theorem anchor_free_core_subset {X B : Taxa} {T : Profile}
    (hsub : B ⊆ X)
    (hfree : ∀ d ∈ B, ¬ cold B (restrict T B) d) :
    B ⊆ ambiguousTaxa X T := by
  sorry

theorem card_disjoint_forest (forest : List Taxa) (hdisj : forest.Pairwise Disjoint) :
    (forest.foldr (fun (A B : Finset Nat) => A ∪ B) ∅).card = (forest.map Finset.card).sum := by
  sorry

theorem core_forest_card {X : Taxa} {T : Profile} (forest : List Taxa)
    (hdisj : forest.Pairwise Disjoint) (hsub : ∀ B ∈ forest, B ⊆ X)
    (hfree : ∀ B ∈ forest, ∀ d ∈ B, ¬ cold B (restrict T B) d) :
    (forest.map Finset.card).sum ≤ 3 * (ambiguous X T).card := by
  sorry

theorem scaffold_card {X : Taxa} {T : Profile} {d : Nat} {groups : List Taxa}
    (h : scaffold X T d groups) : (groups.map Finset.card).sum + 1 = X.card := by
  sorry

theorem simplifyForest_decreases {T : Profile} {A B : List Taxa}
    (h : simplifyForest T A B) :
    (B.map Finset.card).sum < (A.map Finset.card).sum ∨
      ((B.map Finset.card).sum = (A.map Finset.card).sum ∧ B.length < A.length) := by
  sorry

theorem profile_card_as_cell_sum {X : Taxa} {T : Profile} (hT : WellFormed X T) :
    T.card = ∑ q ∈ X.powersetCard 3, (options T q).card := by
  sorry

theorem width_parameter_bound {X : Taxa} {T : Profile} (hT : WellFormed X T) :
    bound X T ≤ X.card + 6 * (ambiguous X T).card := by
  sorry

theorem anchor_free_width {X : Taxa} {T : Profile} (hT : WellFormed X T)
    (hfree : ∀ d ∈ X, ¬ cold X T d) :
    bound X T ≤ 9 * (ambiguous X T).card := by
  sorry


end TripletReflection
