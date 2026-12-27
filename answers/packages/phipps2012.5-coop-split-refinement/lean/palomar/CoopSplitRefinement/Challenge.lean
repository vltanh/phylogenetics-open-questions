module

public import Mathlib.Tactic
public import Mathlib.Basic.NNReal.Basic

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement

open scoped BigOperators NNReal

noncomputable section

structure Edge (m : ℕ) where
  tail : ℕ
  head : ℕ
  labels : Finset (Fin m)
  deriving DecidableEq

abbrev Graph (m : ℕ) := List (Edge m)

variable {m : ℕ}

def LabelStep (G : Graph m) (x y : ℕ) (labels : Finset (Fin m)) : Prop :=
  ∃ e ∈ G, e.labels = labels ∧
    ((e.tail = x ∧ e.head = y) ∨ (e.tail = y ∧ e.head = x))

inductive PathWeight (G : Graph m) (w : Fin m → ℝ≥0) : ℕ → ℕ → ℝ≥0 → Prop
  | nil (u : ℕ) : PathWeight G w u u 0
  | cons {u v z : ℕ} {tags : Finset (Fin m)} {cost : ℝ≥0} :
      LabelStep G u v tags → PathWeight G w v z cost →
        PathWeight G w u z ((∑ s ∈ tags, w s) + cost)

def IsDistance (G : Graph m) (w : Fin m → ℝ≥0) (x y : ℕ) (cost : ℝ≥0) : Prop :=
  IsLeast {c | PathWeight G w x y c} cost

def Reach (G : Graph m) (x y : ℕ) : Prop := ∃ c, PathWeight G (fun _ => 1) x y c

def xorLabels (a b : Finset (Fin m)) : Finset (Fin m) := (a \ b) ∪ (b \ a)

def compatible (G : Graph m) (bits : ℕ → Finset (Fin m)) : Prop :=
  ∀ e ∈ G, e.labels = xorLabels (bits e.tail) (bits e.head)

def hamming (w : Fin m → ℝ≥0) (bits : ℕ → Finset (Fin m)) (u v : ℕ) : ℝ≥0 :=
  ∑ s ∈ xorLabels (bits u) (bits v), w s

def ValidOrders (G : Graph m) (orders : Fin G.length → List (Fin m)) : Prop :=
  ∀ j, (orders j).Nodup ∧ (orders j).toFinset = (G.get j).labels ∧ (orders j) ≠ []

def coreBelow (G : Graph m) (base : ℕ) : Prop :=
  ∀ e ∈ G, e.tail < base ∧ e.head < base

def refined (G : Graph m) (base : ℕ) (orders : Fin G.length → List (Fin m)) : Graph m :=
  (List.finRange G.length).flatMap fun j =>
    let tags := orders j
    let e := G.get j
    let new := (List.range (tags.length - 1)).map fun k => base + (m + 1) * j.val + k
    let pts := e.tail :: (new ++ [e.head])
    (List.zip (List.zip pts pts.tail) tags).map fun ((x, y), s) => ⟨x, y, {s}⟩

def without (G : Graph m) (s : Fin m) : Graph m := G.filter fun e => s ∉ e.labels

def gapPairs : Fin 6 → ℕ × ℕ := ![(0, 2), (0, 3), (0, 4), (1, 3), (1, 6), (3, 5)]

def originalSide (s : Fin 6) (x : Fin 7) : Prop :=
  (gapPairs s).1 < x.val ∧ x.val ≤ (gapPairs s).2

instance (s : Fin 6) (x : Fin 7) : Decidable (originalSide s x) := by
  unfold originalSide
  infer_instance

def target (w : Fin 6 → ℝ≥0) (x y : Fin 7) : ℝ≥0 :=
  ∑ s, if originalSide s x ≠ originalSide s y then w s else 0

def witness : Graph 6 :=
  [⟨0, 7, {2, 1}⟩, ⟨7, 1, {0}⟩, ⟨1, 2, {4, 3}⟩, ⟨2, 3, {0}⟩,
    ⟨3, 8, {3, 1}⟩, ⟨8, 4, {5}⟩, ⟨4, 5, {2}⟩, ⟨5, 6, {5}⟩,
    ⟨6, 0, {4}⟩, ⟨7, 8, {1, 4}⟩, ⟨8, 6, {2}⟩]

def coreBits (v : ℕ) : Finset (Fin 6) :=
  (![∅, {0, 1, 2}, {0, 1, 2, 3, 4}, {1, 2, 3, 4}, {2, 4, 5},
    {4, 5}, {4}, {1, 2}, {2, 4}] : Fin 9 → Finset (Fin 6)) ⟨v % 9, Nat.mod_lt v (Nat.succ_pos 8)⟩

def endpointWord : Fin 12 → Fin 6 := ![2, 1, 0, 4, 3, 0, 3, 1, 5, 2, 5, 4]

def circularArc (a b x : ℕ) : Prop :=
  if a < b then a < x ∧ x < b else a < x ∨ x < b

def gapSet (s : Fin 6) : Finset ℕ := {(gapPairs s).1, (gapPairs s).2}

def incident (s t : Fin 6) : Prop :=
  ¬ Disjoint (gapSet s) (gapSet t) ∨
    circularArc (gapPairs s).1 (gapPairs s).2 (gapPairs t).1 ≠
      circularArc (gapPairs s).1 (gapPairs s).2 (gapPairs t).2

instance (s t : Fin 6) : Decidable (incident s t) := by
  unfold incident gapSet circularArc
  infer_instance

def slotGap (cuts : Finset (Fin 12)) (x y : Fin 12) : Prop :=
  x ∈ cuts ∧ y ∈ cuts ∧ ∀ z ∈ cuts, ¬ circularArc x.val y.val z.val

def arcHas (x y i : Fin 12) : Prop := i = y ∨ circularArc x.val y.val i.val

def cutAdmissible (cuts : Finset (Fin 12)) : Prop :=
  cuts.Nonempty ∧ ∀ x y, slotGap cuts x y → ∀ i j,
    arcHas x y i → arcHas x y j → incident (endpointWord i) (endpointWord j)

instance (cuts : Finset (Fin 12)) : Decidable (cutAdmissible cuts) := by
  unfold cutAdmissible slotGap arcHas circularArc
  infer_instance

def greedy : List ℕ :=
  ((List.range 12).foldl
    (fun (state : List ℕ × List (Fin 6)) k =>
      let i := k + 2
      let label := endpointWord ⟨i % 12, Nat.mod_lt i (Nat.succ_pos 11)⟩
      if ∃ j ∈ state.2, ¬ incident j label then
        (state.1 ++ [(i - 1) % 12], [label])
      else (state.1, label :: state.2))
    ([1], [])).1

abbrev Point := ℚ × ℚ

def onSegment (a b p : Point) : Prop :=
  ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ p.1 = (1 - z) * a.1 + z * b.1 ∧
    p.2 = (1 - z) * a.2 + z * b.2

def vertices (G : Graph m) : Finset ℕ :=
  (G.flatMap fun e => [e.tail, e.head]).toFinset

def hasPlaneDrawing (G : Graph m) (pos : ℕ → Point) : Prop :=
  (∀ u ∈ vertices G, ∀ v ∈ vertices G, pos u = pos v → u = v) ∧
  (∀ e ∈ G, ∀ v ∈ vertices G, onSegment (pos e.tail) (pos e.head) (pos v) →
    v = e.tail ∨ v = e.head) ∧
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → ∀ z,
    onSegment (pos e.tail) (pos e.head) z → onSegment (pos f.tail) (pos f.head) z →
    ∃ v, (v = e.tail ∨ v = e.head) ∧ (v = f.tail ∨ v = f.head) ∧ pos v = z

def parallelDirections (G : Graph m) (pos : ℕ → Point) (u : Fin m → Point) : Prop :=
  ∀ e ∈ G, ∀ s ∈ e.labels,
    let p := pos e.tail
    let q := pos e.head
    let d := u s
    ∃ sign : ℚ, (sign = 1 ∨ sign = -1) ∧ q.1 - p.1 = sign * d.1 ∧ q.2 - p.2 = sign * d.2

def gap (bits : ℕ → Finset (Fin m)) (s : Fin m) (x y : ℕ) : Prop :=
  s ∈ xorLabels (bits x) (bits y)

instance (bits : ℕ → Finset (Fin m)) (s : Fin m) (x y : ℕ) : Decidable (gap bits s x y) :=
  inferInstanceAs (Decidable (s ∈ xorLabels (bits x) (bits y)))

namespace Plane

def turn (a b p : Point) := (b.1-a.1) * (p.2-a.2) - (b.2-a.2) * (p.1-a.1)

end Plane

open Finset

namespace A2

structure Chord (m : ℕ) where
  lo : ℕ
  hi : ℕ
  labels : Finset (Fin m)
  deriving DecidableEq

def crosses (a b : Chord m) : Prop :=
  (a.lo < b.lo ∧ b.lo < a.hi ∧ a.hi < b.hi) ∨
  (b.lo < a.lo ∧ a.lo < b.hi ∧ b.hi < a.hi)

def touches (a b : Chord m) : Prop :=
  a.lo = b.lo ∨ a.lo = b.hi ∨ a.hi = b.lo ∨ a.hi = b.hi ∨ crosses a b

instance {a b : Chord m} : Decidable (crosses a b) := by unfold crosses; infer_instance
instance {a b : Chord m} : Decidable (touches a b) := by unfold touches; infer_instance

/-- A circular problem. Positions of the cuts count preceding endpoints. -/
structure Stage (m : ℕ) where
  names : List ℕ
  chords : List (Chord m)
  parts : List (ℕ × ℕ)
  deriving DecidableEq

namespace Stage

variable (S : Stage m)

def wellFormed : Prop :=
  S.names.Nodup ∧ S.chords.Pairwise (fun a b =>
    (a.lo, a.hi) ≠ (b.lo, b.hi) ∧ Disjoint a.labels b.labels) ∧
  ∀ a ∈ S.chords, a.lo < a.hi ∧ a.hi < S.names.length ∧ a.labels.Nonempty

/-- Every chord reaches a common chord in at most two incompatibility edges. -/
def connected : Prop :=
  ∃ t ∈ S.chords, ∀ a ∈ S.chords, a = t ∨ crosses a t ∨
    ∃ b ∈ S.chords, crosses a b ∧ crosses b t

def separatePair : Prop :=
  ∃ t ∈ S.chords, ∃ a ∈ S.chords, ¬touches t a

instance : Decidable S.wellFormed := by unfold wellFormed; infer_instance
instance : Decidable S.connected := by unfold connected; infer_instance
instance : Decidable S.separatePair := by unfold separatePair; infer_instance

def offset (i : ℕ) (c : Chord m) :=
  ((if c.lo = i then c.hi else c.lo) + S.names.length - i) % S.names.length

def row (i : ℕ) : List (Chord m) :=
  (S.chords.filter (fun c => c.lo == i || c.hi == i)).insertionSort
    (fun a b => S.offset i b ≤ S.offset i a)

def tape := (List.range S.names.length).flatMap S.row

def ordinary := (List.range S.names.length).map fun i =>
  (((List.range i).flatMap S.row).length, S.names[i]?.getD 0)

def boundary : List (ℕ × ℕ) :=
  (S.ordinary ++ S.parts).eraseDups.insertionSort (fun u v => u.1 ≤ v.1)

def slots : Finset ℕ := (S.parts.map Prod.fst).toFinset

def positionsOK : Prop :=
  (S.parts.map Prod.fst).Pairwise (· < ·) ∧
  (S.boundary.map Prod.fst).Nodup ∧ (S.boundary.map Prod.snd).Nodup ∧
  ∀ p ∈ S.boundary, p.1 < S.tape.length

instance : Decidable S.positionsOK := by unfold positionsOK; infer_instance

def endpoint (i : ℕ) : Chord m := S.tape[i]?.getD ⟨0,0,∅⟩

def forbidden (i j : ℕ) := ¬touches (S.endpoint i) (S.endpoint j)

instance {i j : ℕ} : Decidable (S.forbidden i j) := by unfold forbidden; infer_instance

def intervenes (i j z : ℕ) : Prop :=
  if i < j then i < z ∧ z ≤ j else i < z ∨ z ≤ j

instance {i j z : ℕ} : Decidable (intervenes i j z) := by unfold intervenes; infer_instance

def legal (A : Finset ℕ) : Prop :=
  A.Nonempty ∧ A ⊆ range S.tape.length ∧
  ∀ i ∈ range S.tape.length, ∀ j ∈ range S.tape.length, S.forbidden i j →
    ∃ z ∈ A, intervenes i j z

instance {A : Finset ℕ} : Decidable (S.legal A) := by unfold legal; infer_instance

def minimum : Prop := S.legal S.slots ∧ ∀ A, S.legal A → S.slots.card ≤ A.card

def disjointDemands {k : ℕ} (d : Fin k → ℕ × ℕ) : Prop :=
  S.slots.card = k ∧
  (∀ i, (d i).1 < S.tape.length ∧ (d i).2 < S.tape.length ∧ S.forbidden (d i).1 (d i).2) ∧
  (∀ i j, i ≠ j → ∀ z ∈ range S.tape.length,
    intervenes (d i).1 (d i).2 z → ¬intervenes (d j).1 (d j).2 z)

instance {k : ℕ} {d : Fin k → ℕ × ℕ} : Decidable (S.disjointDemands d) := by
  unfold disjointDemands
  infer_instance

def greedy := ((List.range S.tape.length).foldl (fun (st : Finset ℕ × List (Chord m)) k =>
    let i := ((S.parts.head?.getD (0,0)).1 + k) % S.tape.length
    let c := S.endpoint i
    if ∃ a ∈ st.2, ¬touches a c then (insert i st.1, [c])
    else (st.1, c :: st.2)) ({(S.parts.head?.getD (0,0)).1}, [])).1

def span (i j : ℕ) : Finset (Fin m) :=
  let count := (j + S.tape.length - i) % S.tape.length
  (((S.tape ++ S.tape).drop i).take count).foldl (fun a c => a ∪ c.labels) ∅

def polygon : Graph m :=
  (S.boundary.zip (S.boundary.tail ++ S.boundary.take 1)).map fun (u,v) =>
    ⟨u.2, v.2, S.span u.1 v.1⟩

def profile (i : ℕ) : Finset (Fin m) :=
  (S.tape.take i).foldl (fun active c => xorLabels active c.labels) ∅

def restriction (T : Stage m) : Prop :=
  T.wellFormed ∧ T.names = S.parts.map Prod.snd ∧
  ∀ i ∈ range S.parts.length,
    let p := (S.parts[i]?.getD (0,0)).1
    let q := (S.parts[(i+1) % S.parts.length]?.getD (0,0)).1
    xorLabels (S.profile p) (S.profile q) = (T.row i).foldl (fun a c => a ∪ c.labels) ∅

instance {T : Stage m} : Decidable (S.restriction T) := by unfold restriction; infer_instance

def call (T : Stage m) : Prop :=
  S.wellFormed ∧ S.connected ∧ S.separatePair ∧ S.positionsOK ∧
  S.greedy = S.slots ∧ S.minimum ∧ S.restriction T

def trace (T : Stage m) {k : ℕ} (d : Fin k → ℕ × ℕ) : Prop :=
  S.wellFormed ∧ S.connected ∧ S.separatePair ∧ S.positionsOK ∧
  S.greedy = S.slots ∧ S.legal S.slots ∧ S.disjointDemands d ∧ S.restriction T

instance {T : Stage m} {k : ℕ} {d : Fin k → ℕ × ℕ} : Decidable (S.trace T d) := by
  unfold trace
  infer_instance

end Stage

end A2

open A2

namespace Witness

def input : Stage 6 :=
  ⟨List.range 7,
    [⟨0,2,{0}⟩, ⟨0,3,{1}⟩, ⟨0,4,{2}⟩, ⟨1,3,{3}⟩, ⟨1,6,{4}⟩, ⟨3,5,{5}⟩],
    [(2,7), (8,8), (11,6)]⟩

def tree : Stage 6 :=
  ⟨[7,8,6], [⟨0,2,{1,4}⟩, ⟨1,2,{2}⟩], []⟩

def path : Graph 6 :=
  [⟨7,8,{1,4}⟩, ⟨8,6,{2}⟩]

end Witness

namespace Cut

def outer : Stage 20 :=
  ⟨List.range 12,
    [⟨0,4,{0}⟩, ⟨0,5,{1}⟩, ⟨0,6,{2}⟩, ⟨1,3,{3}⟩, ⟨2,8,{4}⟩, ⟨5,10,{5}⟩,
      ⟨7,9,{6}⟩, ⟨9,11,{7}⟩],
    [(0,0), (3,1), (6,4), (8,12), (10,7), (13,13)]⟩

def inner : Stage 20 :=
  ⟨[0,1,4,12,7,13],
    [⟨0,2,{0,1}⟩, ⟨0,3,{2}⟩, ⟨1,4,{4}⟩, ⟨3,5,{5}⟩],
    [(1,14), (5,15)]⟩

def base : Stage 20 :=
  ⟨[14,15], [⟨0,1,{2,4}⟩], []⟩

def outside : Graph 20 :=
  [⟨0,1,{2,1,0}⟩, ⟨1,2,{3}⟩, ⟨2,3,{4}⟩, ⟨3,4,{3}⟩, ⟨4,5,{0}⟩, ⟨5,12,{1}⟩,
    ⟨12,6,{5}⟩, ⟨6,7,{2}⟩, ⟨7,8,{6}⟩, ⟨8,9,{4}⟩, ⟨9,13,{6}⟩, ⟨13,10,{7}⟩,
    ⟨10,11,{5}⟩, ⟨11,0,{7}⟩]

def inside : Graph 20 :=
  [⟨0,14,{2}⟩, ⟨14,1,{0,1}⟩, ⟨1,4,{4}⟩, ⟨4,12,{0,1}⟩, ⟨12,15,{2}⟩,
    ⟨15,7,{5}⟩, ⟨7,13,{4}⟩, ⟨13,0,{5}⟩]

def chord : Graph 20 := [⟨14,15,{2,4}⟩]

def drops : Graph 20 := [⟨14,1,{0,1}⟩, ⟨4,12,{0,1}⟩, ⟨15,7,{5}⟩]

def core : Graph 20 :=
  outside ++ [⟨0,14,{2}⟩, ⟨1,4,{4}⟩, ⟨12,15,{2}⟩, ⟨7,13,{4}⟩, ⟨13,0,{5}⟩] ++ chord

def pendants : Graph 20 :=
  (List.finRange 12).map fun j => ⟨j.val,16+j.val,{⟨8+j.val, Nat.add_lt_add_left j.isLt 8⟩}⟩

def network := core ++ pendants

end Cut

namespace A2

abbrev Faces (m : ℕ) := List (Graph m)

def portion (P : Graph m) (x y : ℕ) : Graph m :=
  ((P ++ P).dropWhile (fun e => e.tail != x)).takeWhile (fun e => e.tail != y)

def petals (P Q : Graph m) (marks : List ℕ) : Faces m :=
  (marks.zip (marks.tail ++ marks.take 1)).map fun (x,y) => portion P x y ++ portion Q x y

def onFace (F : Graph m) (a : Chord m) : Prop :=
  ∃ e ∈ F, ¬Disjoint a.labels e.labels

instance {F : Graph m} {a : Chord m} : Decidable (onFace F a) := by unfold onFace; infer_instance

def clique (S : Stage m) (F : Graph m) : Prop :=
  ∀ a ∈ S.chords, onFace F a → ∀ b ∈ S.chords, onFace F b → touches a b

instance {S : Stage m} {F : Graph m} : Decidable (clique S F) := by unfold clique; infer_instance

def adjacent (fs : Faces m) (e : Edge m) : Faces m := fs.filter fun f => e ∈ f

def allowed (S : Stage m) (fs : Faces m) (e : Edge m) : Prop :=
  (adjacent fs e).length = 2 ∧ clique S (adjacent fs e).flatten

instance {S : Stage m} {fs : Faces m} {e : Edge m} : Decidable (allowed S fs e) := by
  unfold allowed
  infer_instance

def eligible (S : Stage m) (fs : Faces m) (border : Graph m) : Graph m :=
  border.filter fun e => allowed S fs e

def join (fs : Faces m) (e : Edge m) : Faces m :=
  ((adjacent fs e).flatten.filter (· ≠ e)) :: (fs.filter fun f => e ∉ f)

def after (fs : Faces m) (removed : Graph m) := removed.foldl join fs

def prune (S : Stage m) (fs : Faces m) (border removed : Graph m) : Prop :=
  eligible S fs border = removed ∧
  (∀ i ∈ range removed.length, ∀ e ∈ (removed[i]?).toList,
    allowed S (after fs (removed.take i)) e) ∧
  eligible S (after fs removed) (border.filter (· ∉ removed)) = []

instance {S : Stage m} {fs : Faces m} {border removed : Graph m} :
    Decidable (prune S fs border removed) := by unfold prune; infer_instance

end A2

namespace Cut

def faces : A2.Faces 20 :=
  [A2.portion inside 14 15 ++ chord, A2.portion inside 15 14 ++ chord] ++
  A2.petals outside inside inner.names

end Cut

namespace A2

variable {G : Graph m}

def degree (G : Graph m) (v : ℕ) :=
  (G.filter fun e => e.tail = v ∨ e.head = v).length

def rim (P : ℕ → Point) (o n : ℕ) (G : Graph m) : Prop :=
  ∀ i ∈ range n, ∀ v ∈ vertices G,
    v ≠ o+i → v ≠ o+(i+1)%n → 0 < Plane.turn (P (o+i)) (P (o+(i+1)%n)) (P v)

instance {P : ℕ → Point} {o n : ℕ} : Decidable (rim P o n G) := by unfold rim; infer_instance

def coop (G : Graph m) (o n : ℕ) : Prop :=
  (∀ v ∈ vertices G, Reach G v 0) ∧
  (∀ v ∈ vertices G, degree G v = 1 ↔ o ≤ v ∧ v < o+n) ∧
  (∀ i ∈ range n, o+i ∈ vertices G) ∧
  ∃ P : ℕ → Point, hasPlaneDrawing G P ∧ rim P o n G

def toward (G : Graph m) (rank : ℕ → ℕ) : Prop :=
  ∀ v ∈ vertices G, v ≠ 0 → ∃ e ∈ G,
    (e.tail = v ∧ rank e.head < rank v) ∨ (e.head = v ∧ rank e.tail < rank v)

instance {rank : ℕ → ℕ} : Decidable (toward G rank) := by unfold toward; infer_instance

end A2

namespace Cut

def singletonChord (i : Fin 12) : A2.Chord 20 :=
  let a := (i.val+11)%12
  ⟨min a i.val, max a i.val, {⟨8+i.val, Nat.add_lt_add_left i.isLt 8⟩}⟩

def input : A2.Stage 20 :=
  ⟨List.range 12, outer.chords ++ (List.finRange 12).map singletonChord, []⟩

def isolates : Prop :=
  input.wellFormed ∧ (∀ s : Fin 20, ∃ e ∈ input.chords, e.labels = {s}) ∧
  (∀ i : Fin 12,
    (∀ e ∈ input.chords, ¬A2.crosses (singletonChord i) e) ∧
    (∀ j : Fin 12,
      ((singletonChord i).lo < j.val ∧ j.val ≤ (singletonChord i).hi) ↔
        if i.val = 0 then j ≠ i else j = i) ∧
    (⟨i.val,16+i.val,(singletonChord i).labels⟩ : Edge 20) ∈ pendants)

instance : Decidable isolates := by unfold isolates; infer_instance

def pt (v : ℕ) : Point :=
  (![(0,0),(1,1),(2,4),(3,9),(4,16),(5,25),(7,49),(8,64),(9,81),(10,100),(12,144),
     (13,169),(6,36),(11,121),(2,11),(4,21),(-5,-48),(-3,-46),(-1,-40),(1,-30),
     (3,-16),(5,2),(9,50),(11,80),(13,114),(15,152),(19,240),(21,290)] :
    Fin 28 → Point) ⟨v % 28, Nat.mod_lt v (Nat.succ_pos 27)⟩

end Cut

/-- A piece can only meet original vertices of its source edge. All pieces
at a new vertex belong to one source edge. Each label fits the edge budget. -/
def pieceBudget (G H : Graph m) (base : ℕ) (price : Fin m → ℕ) : Prop :=
  ∃ owner : ℕ → Edge m, ∀ e ∈ H, ∃ f ∈ G,
    e.labels.Nonempty ∧ (∀ t ∈ e.labels, price t ≤ ∑ s ∈ f.labels, price s) ∧
    ∀ v ∈ ({e.tail,e.head} : Finset ℕ),
      if v < base then v = f.tail ∨ v = f.head else owner v = f

namespace Cut

def price (s : Fin 20) : ℕ := if s = 2 then 1 else 2

def bits (v : ℕ) : Finset (Fin 20) :=
  (![∅, {0,1,2}, {0,1,2,3}, {0,1,2,3,4}, {0,1,2,4}, {1,2,4}, {2,4,5}, {4,5}, {4,5,6},
      {5,6}, {5,7}, {7}, {2,4}, {5}, {2}, {4}] : Fin 16 → Finset (Fin 20)) ⟨v % 16, Nat.mod_lt v (Nat.succ_pos 15)⟩

def fullBits (v : ℕ) : Finset (Fin 20) :=
  if v < 16 then bits v else insert ⟨(v-8) % 20, Nat.mod_lt (v-8) (Nat.succ_pos 19)⟩ (bits (v-16))

def separates (a : A2.Chord 20) (x y : ℕ) :=
  (a.lo < x ∧ x ≤ a.hi) ≠ (a.lo < y ∧ y ≤ a.hi)

instance {a : A2.Chord 20} {x y : ℕ} : Decidable (separates a x y) := by
  unfold separates
  infer_instance

end Cut

namespace A2

def necessary (G border : Graph m) (X : List ℕ) (w : Fin m → ℝ≥0) : Prop :=
  ∀ e ∈ border, ∃ i ∈ X, ∃ j ∈ X, ∃ d,
    IsDistance G w i j d ∧ ¬IsDistance (G.filter (· ≠ e)) w i j d

/-- A necessary part of the split cut condition when leaf identifiers
are consecutive starting at `o`. -/
def access (G : Graph m) (s : Fin m) (o n : ℕ) : Prop :=
  ∀ v ∈ vertices G, ∃ i : Fin n, Reach (without G s) v (o + i.val)

end A2

namespace Cut

/-- The choices in the nested inscription on the nonsingleton splits. -/
def history (G : Graph 20) : Prop :=
  isolates ∧ outer.call inner ∧ inner.call base ∧
  base.names = [14,15] ∧ base.chords = [⟨0,1,{2,4}⟩] ∧ chord = [⟨14,15,{2,4}⟩] ∧
  outer.polygon = outside ∧ inner.polygon = inside ∧
  A2.prune outer faces inside drops ∧
  core = outside ++ inside.filter (· ∉ drops) ++ chord ∧
  G = core ++ pendants ∧
  ∀ w : Fin 20 → ℝ≥0, (∀ s, 0 < w s) →
    A2.necessary (inside ++ chord) inside inner.names w ∧
    A2.necessary core outside outer.names w

end Cut

/-- The label sequence on an undirected walk through single-label pieces. -/
inductive WordPath (G : Graph m) : ℕ → ℕ → List (Fin m) → Prop
  | nil (x : ℕ) : WordPath G x x []
  | cons {x y z : ℕ} {t : Fin m} {l : List (Fin m)} :
      LabelStep G x y {t} → WordPath G y z l → WordPath G x z (t :: l)

namespace Choices

variable {n : ℕ}

abbrev Pick (n : ℕ) := Fin n → Bool
abbrev Options (n m : ℕ) := Fin n → Bool → Graph m

def assemble (F : Options n m) (p : Pick n) : Graph m :=
  (List.finRange n).flatMap fun i => F i (p i)

def localPoints (F : Options n m) (P : Pick n → ℕ → Point) : Prop :=
  ∀ p q i, p i = q i → ∀ v ∈ vertices (F i (p i)), P p v = P q v

def draws (G : Graph m) (P : ℕ → Point) (u : Fin m → Point) : Prop :=
  hasPlaneDrawing G P ∧ parallelDirections G P u

def pairPick (i j : Fin n) (b c : Bool) : Pick n :=
  fun t => if t = i then b else if t = j then c else false

def conflict (F : Options n m) (P : Pick n → ℕ → Point) (u : Fin m → Point)
    (i j : Fin n) (b c : Bool) : Prop :=
  ¬draws (F i b ++ F j c) (P (pairPick i j b c)) u

def passes (F : Options n m) (P : Pick n → ℕ → Point) (u : Fin m → Point) (p : Pick n) : Prop :=
  ∀ i j b c, conflict F P u i j b c → p i ≠ b ∨ p j ≠ c

end Choices

end

end CoopSplitRefinement

namespace CoopSplitRefinement
open Finset A2 Choices
open scoped BigOperators NNReal
variable {m : ℕ}

theorem path_lower_bound (G : Graph m) (w : Fin m → ℝ≥0)
    (bits : ℕ → Finset (Fin m)) (hb : compatible G bits)
    {x y : ℕ} {c : ℝ≥0} (hp : PathWeight G w x y c) :
    hamming w bits x y ≤ c := by
  sorry

theorem subdivision_distance (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (w : Fin m → ℝ≥0) (x y : ℕ) (hx : x < base) (hy : y < base) (c : ℝ≥0) :
    IsDistance (refined G base orders) w x y c ↔ IsDistance G w x y c := by
  sorry

theorem subdivision_cut (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (s : Fin m) (x y : ℕ) (hx : x < base) (hy : y < base) :
    Reach (without (refined G base orders) s) x y ↔ Reach (without G s) x y := by
  sorry

theorem subdivision_attach (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (s : Fin m) (v : ℕ) (h : v ∈ vertices (refined G base orders)) :
    ∃ u, u ∈ vertices G ∧ u < base ∧ Reach (without (refined G base orders) s) v u := by
  sorry

theorem extend_bits (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (B : ℕ → Finset (Fin m)) (hb : compatible G B) :
    ∃ D : ℕ → Finset (Fin m), compatible (refined G base orders) D ∧ ∀ v < base, D v = B v := by
  sorry

theorem minimal_cuts (G : Graph m) (B : ℕ → Finset (Fin m)) (hb : compatible G B)
    (X : Finset ℕ) (w : Fin m → ℝ≥0) (hw : ∀ s, 0 < w s)
    (dist : ∀ x ∈ X, ∀ y ∈ X, PathWeight G w x y (hamming w B x y))
    (minimal : ∀ H : Graph m, H ⊆ G →
      (∀ x ∈ X, ∀ y ∈ X, PathWeight H w x y (hamming w B x y)) →
      vertices G ⊆ vertices H)
    (base : ℕ) (hbase : coreBelow G base) (hX : ∀ x ∈ X, x < base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders) (s : Fin m) :
    (∀ x ∈ X, ∀ y ∈ X, Reach (without (refined G base orders) s) x y ↔ ¬gap B s x y) ∧
    ∀ v ∈ vertices (refined G base orders), ∃ x ∈ X,
      Reach (without (refined G base orders) s) v x := by
  sorry

theorem essential_minimal (G : Graph m) (B : ℕ → Finset (Fin m)) (hb : compatible G B)
    (X : Finset ℕ) (w : Fin m → ℝ≥0)
    (he : ∀ e ∈ G, ∃ x ∈ X, ∃ y ∈ X,
      ¬IsDistance (G.filter (· ≠ e)) w x y (hamming w B x y))
    (H : Graph m) (hH : H ⊆ G)
    (hd : ∀ x ∈ X, ∀ y ∈ X, PathWeight H w x y (hamming w B x y)) :
    vertices G ⊆ vertices H := by
  sorry

theorem cascade :
    Cut.outer.call Cut.inner ∧ Cut.inner.call Cut.base ∧
    Cut.outer.polygon = Cut.outside ∧ Cut.inner.polygon = Cut.inside ∧
    Cut.base.names = [14,15] ∧ Cut.base.chords = [⟨0,1,{2,4}⟩] ∧
    Cut.chord = [⟨14,15,{2,4}⟩] := by
  sorry

theorem pruning :
    A2.prune Cut.outer Cut.faces Cut.inside Cut.drops ∧
    Cut.core = Cut.outside ++ Cut.inside.filter (· ∉ Cut.drops) ++ Cut.chord ∧
    Cut.network = Cut.core ++ Cut.pendants := by
  sorry

theorem perimeter (w : Fin 20 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    (∀ e ∈ Cut.inside, ∃ i ∈ Cut.inner.names, ∃ j ∈ Cut.inner.names, ∃ d,
      IsDistance (Cut.inside ++ Cut.chord) w i j d ∧
      ¬IsDistance ((Cut.inside ++ Cut.chord).filter (· ≠ e)) w i j d) ∧
    (∀ e ∈ Cut.outside, ∃ i ∈ Cut.outer.names, ∃ j ∈ Cut.outer.names, ∃ d,
      IsDistance Cut.core w i j d ∧ ¬IsDistance (Cut.core.filter (· ≠ e)) w i j d) := by
  sorry

theorem leaf_network : Cut.isolates ∧ coop Cut.network 16 12 := by
  sorry

theorem cut_failure (base : ℕ) (hb : 28 ≤ base)
    (orders : Fin Cut.network.length → List (Fin 20))
    (ho : ValidOrders Cut.network orders) :
    let H := refined Cut.network base orders
    (∀ i : Fin 12, 16+i.val ∈ vertices H) ∧
    ∀ v ∈ ({14,15} : Finset ℕ), v ∈ vertices H ∧
      ∀ t : ℕ, t < 28 → Reach (without H 2) v t → v = t := by
  sorry

theorem counterexample :
    Cut.history Cut.network ∧ A2.coop Cut.network 16 12 ∧
    (∃ orders, ValidOrders Cut.network orders) ∧
    ∀ base : ℕ, 28 ≤ base →
      ¬∃ orders, ValidOrders Cut.network orders ∧
        A2.access (refined Cut.network base orders) 2 16 12 := by
  sorry

theorem arbitrary_labels (H : Graph 20) (h : pieceBudget Cut.network H 28 Cut.price)
    (v : ℕ) (hv : v = 14 ∨ v = 15) (i : Fin 12) :
    ¬Reach (without H 2) v (16+i.val) := by
  sorry

theorem metric_defect (w : Fin 20 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    compatible Cut.network Cut.fullBits ∧
    (∀ i j : Fin 12, ∀ a ∈ Cut.input.chords, ∀ s ∈ a.labels,
      gap Cut.fullBits s (16+i.val) (16+j.val) ↔ Cut.separates a i.val j.val) ∧
    ∀ c, PathWeight Cut.network w 16 21 c → hamming w Cut.fullBits 16 21 < c := by
  sorry

theorem witness_partition :
    cutAdmissible {1, 7, 10} ∧ (∀ cuts, cutAdmissible cuts → 3 ≤ cuts.card) ∧
    greedy = [1, 7, 10] := by
  sorry

theorem witness_call :
    Witness.input.call Witness.tree ∧
    Witness.input.polygon ++ Witness.path = witness ∧
    (∀ a ∈ Witness.tree.chords, ∀ b ∈ Witness.tree.chords, ¬crosses a b) ∧
    (∀ t : Fin 6, ∃ a ∈ Witness.input.chords,
      a.labels = {t} ∧ (a.lo,a.hi) = gapPairs t) ∧
    (∀ i : Fin 12, (Witness.input.endpoint i.val).labels = {endpointWord i}) := by
  sorry

theorem witness_distances (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    compatible witness coreBits ∧
    (∀ i j : Fin 7, IsDistance witness w i.val j.val (target w i j)) ∧
    (∀ e ∈ witness, ∃ i j : Fin 7,
      ¬ IsDistance (witness.filter (· ≠ e)) w i.val j.val (target w i j)) ∧
    hamming w coreBits 7 3 = w 3 + w 4 ∧
    IsDistance witness w 7 3 (w 3 + w 4 + 2 * min (w 0) (w 1)) := by
  sorry

theorem witness_no_geodesic_subdivision (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s)
    (orders : Fin witness.length → List (Fin 6)) (ho : ValidOrders witness orders) :
    ¬ IsDistance (refined witness 9 orders) w 7 3 (hamming w coreBits 7 3) := by
  sorry

theorem witness_repetition
    (orders : Fin witness.length → List (Fin 6)) (ho : ValidOrders witness orders) :
    let H := refined witness 9 orders
    Reach H 7 3 ∧ ∀ l, WordPath H 7 3 l → ¬l.Nodup := by
  sorry

theorem witness_cut (orders : Fin witness.length → List (Fin 6))
    (ho : ValidOrders witness orders) :
    let H := refined witness 9 orders
    (∀ s (i j : Fin 7), Reach (without H s) i.val j.val ↔ originalSide s i = originalSide s j) ∧
    (∀ s v, v ∈ vertices H → ∃ i : Fin 7, Reach (without H s) v i.val) := by
  sorry

theorem witness_cut_and_drawing :
    ∃ (orders : Fin witness.length → List (Fin 6)) (pos : ℕ → Point) (u : Fin 6 → Point),
      ValidOrders witness orders ∧
      let H := refined witness 9 orders
      hasPlaneDrawing H pos ∧ parallelDirections H pos u ∧
      (∀ s, (u s).1 ^ 2 + (u s).2 ^ 2 = 1) ∧
      (∀ s (i j : Fin 7), Reach (without H s) i.val j.val ↔ originalSide s i = originalSide s j) ∧
      (∀ s v, v ∈ vertices H → ∃ i : Fin 7, Reach (without H s) v i.val) := by
  sorry

theorem boolean_drawing {n : ℕ} (F : Options n m) (P : Pick n → ℕ → Point)
    (u : Fin m → Point) (h : localPoints F P) (p : Pick n) :
    draws (assemble F p) (P p) u ↔ passes F P u p := by
  sorry

end CoopSplitRefinement
