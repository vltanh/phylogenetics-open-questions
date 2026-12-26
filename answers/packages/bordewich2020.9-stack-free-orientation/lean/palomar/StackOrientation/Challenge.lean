module
public import Mathlib
@[expose] public noncomputable section

namespace StackOrientation

abbrev Arc := ℕ × ℕ
def edge (u v : ℕ) : Arc := (min u v, max u v)

structure Graph where
  vertices : Finset ℕ
  edges : Finset Arc

def adj (G : Graph) (v : ℕ) : Finset ℕ :=
  G.vertices.filter fun w => edge v w ∈ G.edges

def leaves (G : Graph) : Finset ℕ := G.vertices.filter fun v => (adj G v).card = 1

def ConnectedOn (G : Graph) (U : Finset ℕ) : Prop :=
  U.Nonempty ∧ ∀ S : Finset ℕ, S ⊆ U → S.Nonempty → S ≠ U →
    ∃ u ∈ S, ∃ v ∈ U, v ∉ S ∧ edge u v ∈ G.edges

def Binary (G : Graph) : Prop :=
  (∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 < e.2) ∧
  ConnectedOn G G.vertices ∧ (leaves G).Nonempty ∧
  ∀ v ∈ G.vertices, (adj G v).card = 1 ∨ (adj G v).card = 3

def split (G : Graph) (e : Arc) (r : ℕ) : Graph where
  vertices := insert r G.vertices
  edges := insert (edge e.1 r) (insert (edge e.2 r) (G.edges.erase e))

def parents (A : Finset Arc) (v : ℕ) : Finset ℕ :=
  (A.filter fun e => e.2 = v).image Prod.fst

def allowed (G : Graph) (r v i : ℕ) : Prop :=
  if v = r then i = 0 else if v ∈ leaves G then i = 1 else i = 1 ∨ i = 2

def oriented (H : Graph) (r : ℕ) (A : Finset Arc) : Prop :=
  (∀ a ∈ A, edge a.1 a.2 ∈ H.edges) ∧
  (∀ e ∈ H.edges, ((e.1,e.2) ∈ A ∨ (e.2,e.1) ∈ A) ∧
      ¬ ((e.1,e.2) ∈ A ∧ (e.2,e.1) ∈ A)) ∧
  (∀ v ∈ H.vertices, allowed H r v (parents A v).card) ∧
  ∃ h : ℕ → ℕ, ∀ a ∈ A, h a.1 < h a.2

def «stacks» (A : Finset Arc) : ℕ :=
  (A.filter fun a => (parents A a.1).card = 2 ∧ (parents A a.2).card = 2).card

def reticLeaves (H : Graph) (A : Finset Arc) : ℕ :=
  (A.filter fun a => (parents A a.1).card = 2 ∧ a.2 ∈ leaves H).card

def Ideal (A : Finset Arc) (P : Finset ℕ) : Prop :=
  ∀ a ∈ A, a.2 ∈ P → a.1 ∈ P

def cut (A : Finset Arc) (P : Finset ℕ) : ℕ :=
  (A.filter fun a => a.1 ∈ P ∧ a.2 ∉ P).card

def TwoConnected (G : Graph) (U : Finset ℕ) : Prop :=
  U ⊆ G.vertices ∧ 3 ≤ U.card ∧ ConnectedOn G U ∧
    ∀ u ∈ U, ConnectedOn G (U.erase u)

def cycleRank (G : Graph) (U : Finset ℕ) : ℕ :=
  (G.edges.filter fun e => e.1 ∈ U ∧ e.2 ∈ U).card + 1 - U.card

def HasLevel (G : Graph) (k : ℕ) : Prop :=
  (∀ U, TwoConnected G U → cycleRank G U ≤ k) ∧
  (k = 0 ∨ ∃ U, TwoConnected G U ∧ cycleRank G U = k)

structure Decomp where
  count : ℕ
  bag : ℕ → Finset ℕ
  parent : ℕ → ℕ
  owner : Arc → ℕ

/-- Nodes are numbered with ancestors first. If a vertex in bag i occurs in an
earlier bag, its parent bag must contain it. This is running intersection. -/
def Valid (H : Graph) (T : Decomp) : Prop :=
  0 < T.count ∧ (∀ i < T.count, 0 < i → T.parent i < i) ∧
  (∀ i < T.count, T.bag i ⊆ H.vertices) ∧
  (∀ v ∈ H.vertices, ∃ i < T.count, v ∈ T.bag i) ∧
  (∀ e ∈ H.edges, T.owner e < T.count ∧
    e.1 ∈ T.bag (T.owner e) ∧ e.2 ∈ T.bag (T.owner e)) ∧
  ∀ i < T.count, ∀ j < i, T.bag i ∩ T.bag j ⊆ T.bag (T.parent i)

def WidthLE (T : Decomp) (k : ℕ) : Prop := ∀ i < T.count, (T.bag i).card ≤ k+1

def PathShape (T : Decomp) : Prop := ∀ i < T.count, 0 < i → T.parent i = i-1

abbrev State := List (ℕ × Finset ℕ)
def order (s : State) : List ℕ := s.map Prod.fst
def predSet (s : State) (v : ℕ) : Finset ℕ :=
  ((s.filter fun x => x.1 == v).map Prod.snd).foldr (· ∪ ·) ∅

def Fits (H : Graph) (r : ℕ) (B : Finset ℕ) (s : State) : Prop :=
  (order s).Nodup ∧ (order s).toFinset = B ∧
  ∀ v ∈ B, predSet s v ⊆ adj H v ∧ allowed H r v (predSet s v).card ∧
    ∀ u ∈ B ∩ adj H v, u ∈ predSet s v ↔ (order s).idxOf u < (order s).idxOf v

def restrict (s : State) (B : Finset ℕ) : State := s.filter fun x => x.1 ∈ B

def Agree (T : Decomp) (i j : ℕ) (s t : State) : Prop :=
  restrict s (T.bag i ∩ T.bag j) = restrict t (T.bag i ∩ T.bag j)

def charge (H : Graph) (T : Decomp) (i : ℕ) (s : State) : ℕ :=
  (H.edges.filter fun e => T.owner e = i ∧
    (predSet s e.1).card = 2 ∧ (predSet s e.2).card = 2).card

def Compatible (H : Graph) (r : ℕ) (T : Decomp) (S : ℕ → State) : Prop :=
  (∀ i < T.count, Fits H r (T.bag i) (S i)) ∧
  ∀ i < T.count, 0 < i → Agree T i (T.parent i) (S i) (S (T.parent i))

def familyCost (H : Graph) (T : Decomp) (S : ℕ → State) : ℕ :=
  ∑ i ∈ Finset.range T.count, charge H T i (S i)

def children (T : Decomp) (i : ℕ) : Finset ℕ :=
  (Finset.range T.count).filter fun j => 0 < j ∧ T.parent j = i

/-- Exact-cost form of the min-plus recurrence. A finite table can store just
the minimum per separator, because all child contributions are additive. -/
def TableReach (H : Graph) (r : ℕ) (T : Decomp) : ℕ → ℕ → State → ℕ → Prop
  | 0, i, s, c => Fits H r (T.bag i) s ∧ children T i = ∅ ∧ c = charge H T i s
  | h+1, i, s, c => Fits H r (T.bag i) s ∧
      ∃ (S : ℕ → State) (d : ℕ → ℕ),
        (∀ j ∈ children T i, Agree T i j s (S j) ∧ TableReach H r T h j (S j) (d j)) ∧
        c = charge H T i s + ∑ j ∈ children T i, d j

def Admits (G : Graph) (r s : ℕ) : Prop :=
  ∃ e ∈ G.edges, ∃ A, oriented (split G e r) r A ∧ «stacks» A ≤ s

end StackOrientation

namespace StackOrientation
abbrev Mark := ℕ × Bool

def weight (x y : Mark) : ℕ := if y.1 < x.1 then 1 else 0

def gate (v a b c : Mark) : Prop :=
  v.1 ≠ a.1 ∧ v.1 ≠ b.1 ∧ v.1 ≠ c.1 ∧
  weight v a + weight v b + weight v c = (if v.2 then 2 else 1) ∧
  (v.2 = true → a.2 = false ∧ b.2 = false ∧ c.2 = false)

def tip (v : Mark) : Mark := (v.1+1,false)

def triangle (p x y z q r : Mark) :=
  gate x p y z ∧ gate y x z q ∧ gate z x y r

def ends (a b c u z p q r : Mark) :=
  gate a p u (tip a) ∧ gate b q z (tip b) ∧ gate c r z (tip c) ∧
  gate u a z (tip u) ∧ gate z u b c

end StackOrientation

namespace StackOrientation
abbrev Occ (C : Type) := C × Fin 3
abbrev Pin (C : Type) := Occ C × Bool
abbrev RingData := Fin 4 → Mark
abbrev ClauseData := Fin 5 → Mark
abbrev Feed := ℕ → Fin 3 → Mark

def sat {C : Type} (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) :=
  ∃ v : Occ C → Bool, (∀ i, v i = v (σ i)) ∧ ∀ j, ∃ k : Fin 3, v (j,k) = pos (j,k)

def previous (src : Mark) (F : Feed) (i : ℕ) :=
  if i = 0 then src else F (i-1) 2

def send {C : Type} (N : ℕ) (index : Pin C ≃ Fin N) (src : Mark)
    (F : Feed) (R : Occ C → RingData) :=
  src.1 < (F 0 0).1 ∧
  ∀ i : Fin N, let p := index.symm i
               triangle (previous src F i.val) (F i.val 0) (F i.val 1) (F i.val 2)
                 (R p.1 (if p.2 then 1 else 0)) (if i.val+1 < N then F (i.val+1) 0 else tip (F i.val 2))

def output (v : RingData) (positive : Bool) := if positive then v 2 else v 3

def segment (v : RingData) (prevD nextA p q socket : Mark) (positive : Bool) :=
  gate (v 0) p (v 1) prevD ∧ gate (v 1) q (v 0) (v 2) ∧
  gate (v 2) (v 1) (v 3) (if positive then socket else tip (v 2)) ∧
  gate (v 3) nextA (v 2) (if positive then tip (v 3) else socket)

def connect (v : ClauseData) (p q r : Mark) := ends (v 0) (v 1) (v 2) (v 3) (v 4) p q r

def route {C : Type} (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool)
    (N : ℕ) (index : Pin C ≃ Fin N) (src : Mark) (F : Feed)
    (R : Occ C → RingData) (K : C → ClauseData) :=
  send N index src F R ∧
  (∀ i, segment (R i) (R (σ.symm i) 3) (R (σ i) 0)
      (F (index (i,false)).val 1) (F (index (i,true)).val 1)
      (K i.1 (Fin.castSucc (Fin.castSucc i.2))) (pos i)) ∧
  ∀ j, connect (K j) (output (R (j,0)) (pos (j,0))) (output (R (j,1)) (pos (j,1)))
                     (output (R (j,2)) (pos (j,2)))

end StackOrientation

namespace StackOrientation
abbrev Hub (C : Type) (N : ℕ) :=
  (Fin N × Fin 3) ⊕ ((Occ C × Fin 4) ⊕ (C × Fin 5))

variable {C : Type} {N : ℕ}

def supply (i : Fin N) (a : Fin 3) : Hub C N := .inl (i,a)
def loopNode (i : Occ C) (a : Fin 4) : Hub C N := .inr (.inl (i,a))
def terminal (j : C) (a : Fin 5) : Hub C N := .inr (.inr (j,a))
def start (hn : 0 < N) : Hub C N := supply ⟨0,hn⟩ 0

/-- The outer none is the bridge socket. An inner none is a private leaf. -/
abbrev Socket (C : Type) (N : ℕ) := Option (Option (Hub C N))
def plug (u : Hub C N) : Socket C N := some (some u)

def cable (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) (idx : Pin C ≃ Fin N) :
    Hub C N → Fin 3 → Socket C N
  | .inl (i,a) =>
    let x := supply (C:=C) i
    let p := idx.symm i
    let prev := if i.val = 0 then none else plug (supply ⟨i.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ 2)
    let next := if h : i.val+1 < N then plug (supply ⟨i.val+1,h⟩ 0) else some none
    ![![prev,plug (x 1),plug (x 2)],
      ![plug (x 0),plug (x 2),plug (loopNode p.1 (if p.2 then 1 else 0))],
      ![plug (x 0),plug (x 1),next]] a
  | .inr (.inl (i,a)) =>
    let x := fun k => plug (N:=N) (loopNode i k)
    let y := plug (N:=N) (terminal i.1 i.2.castSucc.castSucc)
    ![![plug (supply (idx (i,false)) 1),x 1,plug (loopNode (σ.symm i) 3)],
      ![plug (supply (idx (i,true)) 1),x 0,x 2],
      ![x 1,x 3,if pos i then y else some none],
      ![plug (loopNode (σ i) 0),x 2,if pos i then some none else y]] a
  | .inr (.inr (j,a)) =>
    let x := fun k => plug (N:=N) (terminal j k)
    let y := fun k => plug (N:=N) (loopNode (j,k) (if pos (j,k) then 2 else 3))
    ![![y 0,x 3,some none],![y 1,x 4,some none],![y 2,x 4,some none],
      ![x 0,x 4,some none],![x 3,x 1,x 2]] a

abbrev Cabling (C : Type) (N : ℕ) := Hub C N → Fin 3 → Socket C N
abbrev Site (C : Type) (N : ℕ) := Option (Bool × Hub C N × Fin 3)

def readSocket (src : Mark) (l : Hub C N → Mark) (x : Hub C N) : Socket C N → Mark
  | none => src
  | some none => tip (l x)
  | some (some y) => l y

def intact (W : Cabling C N) (src : Mark) (l : Hub C N → Mark) :=
  ∀ x, let w := fun k => readSocket src l x (W x k)
       gate (l x) (w 0) (w 1) (w 2)

open Classical in
def rootedAt (W : Cabling C N) (hn : 0 < N) (site : Site C N) :=
  ∃ L : Bool → Hub C N → Mark,
    match site with
    | none => ∀ b, intact W (0,false) (L b)
    | some (b,x,k) =>
      W x k ≠ none ∧ intact W (L b (start hn)) (L (!b)) ∧
      ∀ u, let w := fun j =>
             if (u = x ∧ W u j = W x k) ∨ (W x k = plug u ∧ W u j = plug x)
             then (0,false)
             else readSocket (L (!b) (start hn)) (L b) u (W u j)
           gate (L b u) (w 0) (w 1) (w 2)

end StackOrientation

namespace StackOrientation
variable {C : Type} {N : ℕ}

def reciprocal (W : Cabling C N) (hn : 0 < N) (x : Hub C N) (k : Fin 3) :=
  match W x k with
  | none => x = start hn ∧ k = 0
  | some none => True
  | some (some y) => x ≠ y ∧ ∃ j, W y j = plug x

def validCables (W : Cabling C N) (hn : 0 < N) :=
  W (start hn) 0 = none ∧ (∃ x k, W x k = some none) ∧
  (∀ x, Function.Injective (W x)) ∧ (∀ x k, reciprocal W hn x k) ∧
  ∀ S : Set (Hub C N), start hn ∈ S →
    (∀ x k y, W x k = plug y → (x ∈ S ↔ y ∈ S)) → ∀ v, v ∈ S

end StackOrientation

namespace StackOrientation
variable {C : Type} {N : ℕ}

def degreesOnly (W : Cabling C N) (l : Hub C N → Mark) :=
  ∀ x, let f := fun k => (readSocket (0,false) l x (W x k)).1
       gate (l x) (f 0,false) (f 1,false) (f 2,false)

end StackOrientation

namespace StackOrientationChallenge
open StackOrientation

theorem prefix_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) {P : Finset ℕ} (hP : Ideal A P) :
    cut A P ≤ (leaves G).card + reticLeaves (split G e r) A + «stacks» A := by
  sorry

theorem path_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) :
    ∃ T, Valid (split G e r) T ∧ PathShape T ∧
      WidthLE T ((leaves G).card + reticLeaves (split G e r) A + «stacks» A) := by
  sorry

theorem input_width {G : Graph} {r s : ℕ} (hG : Binary G)
    (hr : r ∉ G.vertices) (h : Admits G r s) :
    ∃ T, Valid G T ∧ WidthLE T (2 * (leaves G).card + s) := by
  sorry

theorem sharp_cut (L : ℕ) (hL : 2 ≤ L) :
    ∃ (G : Graph) (e : Arc) (r : ℕ) (A : Finset Arc) (P : Finset ℕ),
      Binary G ∧ (leaves G).card = L ∧ e ∈ G.edges ∧ r ∉ G.vertices ∧
      oriented (split G e r) r A ∧ «stacks» A = 0 ∧ Ideal A P ∧ cut A P = 2*L := by
  sorry

theorem strip_level (t : ℕ) (ht : 0 < t) :
    ∃ (G : Graph) (r : ℕ), Binary G ∧ (leaves G).card = 2 ∧
      r ∉ G.vertices ∧ Admits G r 0 ∧ HasLevel G (2*t) := by
  sorry

theorem compatible_cost_iff {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ S, Compatible (split G e r) r T S ∧ familyCost (split G e r) T S = c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  sorry

theorem table_exact {G : Graph} {e : Arc} {r : ℕ} {T : Decomp}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hT : Valid (split G e r) T) (c : ℕ) :
    (∃ s, TableReach (split G e r) r T T.count 0 s c) ↔
      ∃ A, oriented (split G e r) r A ∧ «stacks» A = c := by
  sorry

theorem state_bound {G : Graph} {e : Arc} {r : ℕ} (hG : Binary G)
    (he : e ∈ G.edges) (hr : r ∉ G.vertices) (B : Finset ℕ)
    (hB : B ⊆ (split G e r).vertices) :
    {s : State | Fits (split G e r) r B s}.Finite ∧
    {s : State | Fits (split G e r) r B s}.ncard ≤ B.card.factorial * 6^B.card := by
  sorry

theorem all_root_tables {G : Graph} {r s : ℕ} (hG : Binary G)
    (hr : r ∉ G.vertices) (T : Arc → Decomp)
    (hT : ∀ e ∈ G.edges, Valid (split G e r) (T e)) :
    Admits G r s ↔ ∃ e ∈ G.edges, ∃ c ≤ s, ∃ st,
      TableReach (split G e r) r (T e) (T e).count 0 st c := by
  sorry

theorem viable {C : Type} {N : ℕ} (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool)
    (idx : Pin C ≃ Fin N) : ∃ l, degreesOnly (cable σ pos idx) l := by sorry

theorem bridge_in {H : Graph} {r : ℕ} {A : Finset Arc} (ha : oriented H r A)
    {U : Finset ℕ} (hne : U.Nonempty) (hU : U ⊆ H.vertices) (hr : r ∉ U) {a b : ℕ}
    (only : ∀ v ∈ U, ∀ u ∉ U, edge u v ∈ H.edges → u = a ∧ v = b) :
    (a,b) ∈ A := by sorry

theorem sat_iff {C : Type} [Fintype C] (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool)
    (N : ℕ) (index : Pin C ≃ Fin N) :
    sat σ pos ↔ ∃ F R K, route σ pos N index (0,false) F R K := by sorry

theorem wiring_valid {C : Type} {N : ℕ} (hn : 0 < N)
    (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) (idx : Pin C ≃ Fin N) :
    validCables (cable σ pos idx) hn := by sorry

theorem bridge_iff {C : Type} [Fintype C] {N : ℕ} (hn : 0 < N)
    (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) (idx : Pin C ≃ Fin N) :
    sat σ pos ↔ rootedAt (cable σ pos idx) hn none := by sorry

theorem arbitrary_iff {C : Type} [Fintype C] {N : ℕ} (hn : 0 < N)
    (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) (idx : Pin C ≃ Fin N) :
    sat σ pos ↔ ∃ site, rootedAt (cable σ pos idx) hn site := by sorry

end StackOrientationChallenge
