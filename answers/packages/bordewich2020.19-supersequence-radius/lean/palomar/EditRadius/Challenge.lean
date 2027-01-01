module

public import Mathlib

@[expose] public noncomputable section

namespace EditRadius

/-- Input symbols may be indexed by natural numbers. -/
abbrev Word := List Nat

open Finset

/-- An alignment of cost at most the first argument. -/
inductive Path : ℕ → Word → Word → Prop
  | nil {n} : Path n [] []
  | drop {n u v} (a : ℕ) : Path n u v → Path (n+1) (a::u) v
  | add {n u v} (b : ℕ) : Path n u v → Path (n+1) u (b::v)
  | pair {n i u v a b} : (a = b ∨ 1 ≤ i) → Path n u v → Path (n+i) (a::u) (b::v)

/-- Columns of the comparison, including the destination symbols on the input side. -/
inductive Replay : ℕ → Word → Word → Word → Prop
  | nil : Replay 0 [] [] []
  | drop {n u v w} (a b : ℕ) : Replay n u v w → Replay (n+1) (a::u) (b::v) w
  | add {n u v w} (c : ℕ) : Replay n u v w → Replay (n+1) u v (c::w)
  | pair {n i u v w a b c} : (a = c ∨ 1 ≤ i) → (a = c → b = c) →
      Replay n u v w → Replay (n+i) (a::u) (b::v) (c::w)

def copies (u : Word) (j : ℕ) := (List.replicate j u).flatten

/-- In a periodic region the indices count untouched periods on each side.
A block gives its alignment against the corresponding query power. -/
inductive Slides (u : Word) : ℕ → ℕ → ℕ → Word → Word → Word → Prop
  | gap {a b n x} : Path n (copies u a) x →
      Slides u a b n (copies u a) (copies u b) x
  | move {c n s t} : Replay n s t (copies u c) →
      Slides u 0 0 n s t (copies u c)
  | cat {a b c d n m s t x v w y} : Slides u a b n s t x → Slides u c d m v w y →
      Slides u (a+c) (b+d) (n+m) (s++v) (t++w) (x++y)

/-- A comparison cut into fixed spans, erased groups, and periodic regions.
The second word has the destination's private groups removed. -/
inductive Spans : ℕ → ℕ → Word → Word → Word → Prop
  | fixed {n s t x} : Replay n s t x → Spans 0 n s t x
  | erase {n k s x} : Path n s x → (∀ i, Path i s x → k ≤ i) → Spans k n s x x
  | periodic {u a n s t x} : Slides u a a n s t x → Spans 0 n s t x
  | cat {k l n m s t x v w y} : Spans k n s t x → Spans l m v w y →
      Spans (k+l) (n+m) (s++v) (t++w) (x++y)

def transport (r : ℕ) (s t x : Word) :=
  ∃ k n y, n ≤ r ∧ Path k t y ∧ Spans k n s y x

def windowPeriod (f : ℕ → ℕ) (a l p : ℕ) :=
  ∀ j, j+p < l → f (a+j) = f (a+(j+p))

def primitivePeriod (f : ℕ → ℕ) (p : ℕ) :=
  0 < p ∧ (∀ i, f i = f (i%p)) ∧ ∀ d, 0 < d → d < p → ∃ i < p, f i ≠ f (d+i)

abbrev Label := ℕ × ℕ
abbrev Link := Label × Label
abbrev Vote := Label × ℕ
abbrev Row := Vote ⊕ (Link ⊕ ℕ)
abbrev Letter := Label ⊕ Row
abbrev Text := ℕ → Letter
abbrev Pairs := Finset (ℕ × ℕ)

def aligned (l m : ℕ) (a : Pairs) :=
  a ⊆ range l ×ˢ range m ∧ ∀ p ∈ a, ∀ q ∈ a, p.1 < q.1 ↔ p.2 < q.2

def exactPairs (x y : Text) (a : Pairs) := a.filter fun p => x p.1 = y p.2

def expense (l m : ℕ) (x y : Text) (a : Pairs) := l+m-a.card-(exactPairs x y a).card

open Classical in
def costs (l m : ℕ) (x y : Text) :=
  (((range l ×ˢ range m).powerset).filter (aligned l m)).image (expense l m x y)

theorem costs_ne (l m : ℕ) (x y : Text) : (costs l m x y).Nonempty :=
  ⟨_,mem_image.mpr ⟨∅,by simp [aligned],rfl⟩⟩

def edit (l m : ℕ) (x y : Text) := (costs l m x y).min' (costs_ne l m x y)

def votes (m : ℕ) (V : Finset ℕ) (b : ℕ) := (range m ×ˢ V) ×ˢ range b

def corpus (m : ℕ) (V : Finset ℕ) (E : Finset Link) (b n : ℕ) :=
  (votes m V b).disjSum (E.disjSum (range n))

def rowText (r : Row) (i : ℕ) : Letter :=
  match r with
  | .inl (u,_) => if i = u.1 then .inl u else .inr r
  | .inr (.inl (u,v)) => if i = u.1+1 then .inl u else if i = v.1+1 then .inl v else .inr r
  | .inr (.inr _) => .inr r

def priced (l m : ℕ) (x : Text) (S : Finset Row) := ∑ r ∈ S, edit l m x (rowText r)

def choiceText (f : ℕ → ℕ) : Text := fun i => .inl (i,f i)
def assignment (m : ℕ) (V : Finset ℕ) (f : ℕ → ℕ) := ∀ i < m, f i ∈ V

def pairOK (m : ℕ) (V : Finset ℕ) (e : Link) :=
  e.1.1 < e.2.1 ∧ e.2.1+1 < m ∧ e.1.2 ∈ V ∧ e.2.2 ∈ V

def earns (f : ℕ → ℕ) (e : Link) : Prop := f e.1.1 = e.1.2 ∧ f e.2.1 = e.2.2

instance (f : ℕ → ℕ) (e : Link) : Decidable (earns f e) := by unfold earns; infer_instance

def earned (E : Finset Link) (f : ℕ → ℕ) := (E.filter (earns f)).card

abbrev Edges := Finset (ℕ × ℕ)

def pairsOf (k : ℕ) : Edges := ((range k) ×ˢ (range k)).filter fun p => p.1 < p.2

def picked (k : ℕ) (V : Finset ℕ) (G : Edges) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < k, f i ∈ V) ∧ ∀ i j, i < j → j < k → (f i,f j) ∈ G

def edgeList (k : ℕ) (V : Finset ℕ) (G : Edges) : Finset Link :=
  ((range k ×ˢ V) ×ˢ (range k ×ˢ V)).filter fun e =>
    e.1.1 < e.2.1 ∧ (e.1.2,e.2.2) ∈ G

def multiplicity (m : ℕ) (E : Finset Link) := m*(E.card+1)+1
def padding (m : ℕ) (E : Finset Link) := (m+1)*(multiplicity m E + (E.card+1))+1

def instanceRows (k : ℕ) (V : Finset ℕ) (G : Edges) :=
  let E := edgeList k V G
  corpus (k+1) V E (multiplicity (k+1) E) (padding (k+1) E)

def choiceBudget (k : ℕ) (V : Finset ℕ) (G : Edges) (l : ℕ) (x : Text) :=
  priced l (k+1) x (instanceRows k V G) +
    ((k+1)*multiplicity (k+1) (edgeList k V G) + (pairsOf k).card) ≤ (instanceRows k V G).card*(k+1)

/-! ### Levenshtein distance and counting exceptions -/

def lev (s t : Word) := sInf {n | Path n s t}

def spell (code : Letter → ℕ) (l : ℕ) (x : Text) : Word :=
  (List.range l).map fun i => code (x i)

def ballCount (l m : ℕ) (x : Text) (S : Finset Row) :=
  (S.filter fun t => edit l m x (rowText t) < m).card

def enoughRows (k : ℕ) (V : Finset ℕ) (G : Edges) :=
  (k+1)*multiplicity (k+1) (edgeList k V G) + (pairsOf k).card

/-! ### Integer weights for rounding the number of periods -/

abbrev Count (E : ℕ) := Fin (E+1)

def sep (p : ℕ) {E : ℕ} (c e : Count E) := Nat.dist (p*c.val) (p*e.val)

def mass {A : Type} [Fintype A] (w : A → ℕ) := ∑ e, w e

def bill {A : Type} [Fintype A] (w : A → ℕ) (h : A → ℕ) := ∑ e, w e * h e

def sideLaw {E : ℕ} (p l : ℕ) (g w : Count E → ℕ) : Prop :=
  0 < mass w ∧ mass w ≤ p*(E+1) ∧
    ∀ c, g c = Nat.dist (p*c.val) l →
      bill w (sep p c) ≤ mass w * g c ∧
      (bill w (sep p c) = mass w * g c →
        ∃ e, 0 < w e ∧ sep p c e = g c + g e)

def rounds {A : Type} [Fintype A] (d : A → A → ℕ) (g w : A → ℕ) : Prop :=
  0 < mass w ∧ ∀ c,
    bill w (d c) ≤ mass w * g c ∧
    (bill w (d c) = mass w * g c → ∃ e, 0 < w e ∧ d c e = g c + g e)

/-! ### Independent rounding and the role of ties -/

def jointMass {ι A : Type} [Fintype ι] (w : ι → A → ℕ) (c : ι → A) :=
  ∏ i, w i (c i)

def travel {ι A : Type} [Fintype ι] (d : ι → A → A → ℕ) (c e : ι → A) :=
  ∑ i, d i (c i) (e i)

def penalty {ι A : Type} [Fintype ι] (g : ι → A → ℕ) (c : ι → A) :=
  ∑ i, g i (c i)

def upperCost {A : Type} (Z : A → Word) (g : A → ℕ) (T : Word) :=
  sInf (Set.range fun c => lev T (Z c) + g c)

def activeRows {A I : Type} [Fintype A] [Fintype I] (Z : A → Word)
    (g w : A → ℕ) (T : I → Word) :=
  univ.filter fun i => bill w (fun e => lev (T i) (Z e)) < mass w * upperCost Z g (T i)

/-! ### Scripts relative to a word -/

structure Event where
  pos : ℕ
  read : Bool
  emit : Option ℕ
deriving DecidableEq

def advance (a : Event) := a.pos + a.read.toNat

def eventOK (L : ℕ) (A : Finset ℕ) (i : ℕ) (a : Event) :=
  i ≤ a.pos ∧ advance a ≤ L ∧ (a.read = true ∨ a.emit ≠ none) ∧
    ∀ c ∈ a.emit, c ∈ A

def legal (L : ℕ) (A : Finset ℕ) : ℕ → List Event → Prop
  | _, [] => True
  | i, a::s => eventOK L A i a ∧ legal L A (advance a) s

def write : ℕ → Word → List Event → Word
  | _, w, [] => w
  | i, w, a::s => w.take (a.pos-i) ++ a.emit.toList ++
      write (advance a) (w.drop (advance a-i)) s

def inside (A : Finset ℕ) (w : Word) := ∀ c ∈ w, c ∈ A

def steps (L : ℕ) (A : Finset ℕ) : Finset Event :=
  ((range (L+1) ×ˢ (univ ×ˢ (insert none (A.image some)) : Finset (Bool × Option ℕ)))).image
    fun x => ⟨x.1,x.2.1,x.2.2⟩

def D (r : ℕ) := 4*r+1
def G (r : ℕ) := 20*D r
def H (r : ℕ) := 100*(D r)^2

structure Grid where
  segment : ℕ → ℕ
  first : ℕ → ℕ
  last : ℕ → ℕ
  period : ℕ → ℕ

abbrev Key := ℕ × ℕ × ℕ

def labelKeys (P : Grid) (j : ℕ) (a : Event) : Finset Key :=
  insert (j,0,P.segment a.pos) (insert (j,1,a.pos)
    (a.emit.toFinset.image fun c => (j,2,c)))

def traceKeys (P : Grid) : ℕ → List Event → Finset Key
  | _, [] => ∅
  | j, a::s => labelKeys P j a ∪ traceKeys P (j+1) s

def around (v d : ℕ) := (range (2*d+1)).image fun t => v+t-d

def localView (P : Grid) (r : ℕ) (a : Event) : Finset Key :=
  (range r).biUnion fun j =>
    ((around (P.segment a.pos) (2*G r)).image fun i => (j,0,i)) ∪
    ((around a.pos (4*H r)).image fun i => (j,1,i)) ∪
    (a.emit.toFinset.image fun c => (j,2,c))

def query (P : Grid) (r : ℕ) (t : List Event) :=
  t.toFinset.biUnion (localView P r)

def querySize (r : ℕ) := 2*r*r*(4*G r + 8*H r + 3)

def radix (r : ℕ) := 6*H r + 4*G r + 2*D r + 3

def cap (r n : ℕ) := (⟨min n (radix r - 1),by unfold radix; omega⟩ : Fin (radix r))

def nearLetter (r : ℕ) (W : Word) (a : Event) :=
  ((List.range (2*D r+1)).find? fun t =>
    decide (D r ≤ a.pos+t ∧ W[a.pos+t-D r]? = a.emit ∧ a.emit ≠ none)).getD (2*D r+1)

abbrev Shape (r : ℕ) := Bool × Bool × (Fin 7 → Fin (radix r))

def shape (P : Grid) (r : ℕ) (W : Word) (prev : Option Event) (a : Event) : Shape r :=
  let l := a.pos - P.first a.pos
  let p := P.period a.pos
  let field : Fin 7 → ℕ := ![l, P.last a.pos - a.pos, p, l%p, nearLetter r W a,
    prev.elim 0 (fun b => P.segment a.pos - P.segment b.pos),
    prev.elim 0 (fun b => a.pos - b.pos)]
  (a.read,a.emit.isSome,fun i => cap r (field i))

def profile (P : Grid) (r : ℕ) (W : Word) :
    Option Event → List Event → List (Shape r)
  | _, [] => []
  | prev, a::s => shape P r W prev a :: profile P r W (some a) s

def layer (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (K : Finset Key) :
    ℕ → Option Event → List (Shape r) → Prop
  | j, _, [] => ∀ z ∈ K, z.1 < j
  | j, prev, x::xs => ∃ a ∈ steps W.length A,
      eventOK W.length A (prev.elim 0 advance) a ∧ shape P r W prev a = x ∧
      (∀ z ∈ K, z.1 = j → z ∈ labelKeys P j a) ∧
      layer P r W A K (j+1) (some a) xs

/-! ### Branching on positive information -/

variable {κ : Type} [DecidableEq κ] in
def visits (moves : Finset κ → Finset κ) : ℕ → Finset κ → Finset (Finset κ)
  | 0, J => {J}
  | d+1, J => insert J ((moves J).biUnion fun a => visits moves d (insert a J))

def codes (α : Type) [Fintype α] [DecidableEq α] : ℕ → Finset (List α)
  | 0 => {[]}
  | d+1 => insert [] ((univ ×ˢ codes α d).image fun (a,x) => a :: x)

def sampleRows {I : Type} (t : ℕ) (S : Finset I) : Finset I :=
  if h : t < S.card then (Finset.exists_subset_card_eq (show t+1 ≤ S.card from h)).choose
  else ∅

def failed {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (X : Word) :=
  univ.filter fun i => b i < lev X (T i)

def optimumScript (W X : Word) (A : Finset ℕ) (s : List Event) :=
  legal W.length A 0 s ∧ write 0 W s = X ∧ s.length = lev W X

open scoped Classical in
def view (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (X : Word) : Finset Key :=
  if h : ∃ s, optimumScript W X A s then query P r (h.choose.take (2*r)) else ∅

def realizes (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (xs : List (Shape r))
    (J : Finset Key) (s : List Event) :=
  legal W.length A 0 s ∧ profile P r W none s = xs ∧ J ⊆ traceKeys P 0 s

open scoped Classical in
def trial (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (xs : List (Shape r))
    (J : Finset Key) : Option (List Event) :=
  if h : ∃ s, realizes P r W A xs J s then some h.choose else none

def advice {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (xs : List (Shape r))
    (J : Finset Key) : Finset Key :=
  match trial P r W A xs J with
  | none => ∅
  | some y =>
    (sampleRows t (failed T b (write 0 W y))).biUnion fun i =>
      view P r W A (T i) \ traceKeys P 0 y

def cuts (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (X : Word) :=
  ∀ s t z, legal W.length A 0 s → s.length = lev W (write 0 W s) → s.length ≤ r →
    legal W.length A 0 t → optimumScript W X A z → z.length ≤ 2*r →
    profile P r W none s = profile P r W none t →
    traceKeys P 0 s ∩ query P r z ⊆ traceKeys P 0 t →
    ∀ b ≤ r, Path b (write 0 W s) X → transport b (write 0 W s) (write 0 W t) X

def accepts {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (lengthOK : ℕ → Prop) :=
  ∃ xs ∈ codes (Shape r) r,
    ∃ J ∈ visits (advice T b t P r W A xs) (3*r) ∅,
      ∃ s, trial P r W A xs J = some s ∧ lengthOK (write 0 W s).length ∧
        (failed T b (write 0 W s)).card ≤ t

/-! ### Free intervals in a median template -/

inductive Layout {q : ℕ} (U A : Fin q → Word) :
    Finset (Fin q) → Word → ((Fin q → ℕ) → Word) → Prop
  | fixed (x) : Layout U A ∅ x (fun _ => x)
  | piece (i) : Layout U A {i} (A i) (fun c => copies (U i) (c i))
  | cat {s t x y f g} : Disjoint s t → Layout U A s x f → Layout U A t y g →
      Layout U A (s ∪ t) (x++y) (fun c => f c ++ g c)

inductive SplitAt {q : ℕ} (U A : Fin q → Word) (c : Fin q → ℕ) :
    Finset (Fin q) → Word → Word → Word → ℕ → Prop
  | fixed {x t n} : Path n t x → SplitAt U A c ∅ x t x n
  | piece {i h j v f n} : A i = copies (U i) h ++ f ++ copies (U i) j →
      c i = h+v+j → Path n (copies (U i) v) f →
      SplitAt U A c {i} f (copies (U i) v) (copies (U i) v) n
  | cat {s t x y u v a b n m} : Disjoint s t →
      SplitAt U A c s x u a n → SplitAt U A c t y v b m →
      SplitAt U A c (s ∪ t) (x++y) (u++v) (a++b) (n+m)

abbrev VectorOf (q E : ℕ) := Fin q → Count E

def restrictTo {q : ℕ} (Z : (Fin q → ℕ) → Word) (E : ℕ) (c : VectorOf q E) :=
  Z (fun i => (c i).val)

def jump {q : ℕ} (U : Fin q → Word) (E : ℕ) (i : Fin q) := sep (E:=E) (U i).length
def gapFee {q : ℕ} (U A : Fin q → Word) (E : ℕ) (i : Fin q) (c : Count E) :=
  lev (A i) (copies (U i) c.val)

def maxFee (D E r : ℕ) := r*D*E
def maxMass (D E r : ℕ) := (2*D^2*(E+1)^2)^r
def divisor (D E r : ℕ) := 2*maxFee D E r*maxMass D E r*r

structure Node (I K : Type) where
  q : ℕ
  U : Fin q → Word
  A : Fin q → Word
  Z : (Fin q → ℕ) → Word
  Y : Word
  hits : I → Finset K

def fits {q : ℕ} (U A : Fin q → Word) (D E r : ℕ) :=
  0 < D ∧ q ≤ r ∧ ∀ i, 0 < (U i).length ∧ (U i).length ≤ D ∧ (A i).length+r ≤ E

def rule {q : ℕ} (U A : Fin q → Word) (D E r : ℕ) (w : VectorOf q E → ℕ) :=
  rounds (travel (jump U E)) (penalty (gapFee U A E)) w ∧ mass w ≤ maxMass D E r

open scoped Classical in
def weight {q : ℕ} (U A : Fin q → Word) (D E r : ℕ) :=
  if h : ∃ w, rule U A D E r w then h.choose else (fun _ : VectorOf q E => 0)

def signal {I K : Type} [Fintype I] (N : Node I K) (T : I → Word) (D E r : ℕ) :=
  activeRows (restrictTo N.Z E) (penalty (gapFee N.U N.A E)) (weight N.U N.A D E r) T

def candidates {I K : Type} [DecidableEq K] (S : Finset I) (keys : I → Finset K) (d : ℕ) :=
  (S.biUnion keys).filter fun a => S.card ≤ d * (S.filter fun i => a ∈ keys i).card

def locate {I K : Type} [Fintype I] [DecidableEq K] (N : Finset K → Node I K)
    (T : I → Word) (D E r : ℕ) (J : Finset K) :=
  candidates (signal (N J) T D E r) (N J).hits (divisor D E r)

def cleanRow {I K : Type} (N : Node I K) (X T : Word) (r : ℕ) :=
  lev T X ≤ r ∧ ∃ c, SplitAt N.U N.A c univ X T (N.Z c) (lev T X)

/-! ### Greedy partition of the anchor -/

def B (r : ℕ) := 10 * D r

def glyph (W : Word) (i : ℕ) := W[i]?.getD 0

def shortPeriods (W : Word) (r a b : ℕ) :=
  {p : ℕ | 0 < p ∧ p ≤ D r ∧ windowPeriod (glyph W) a (b-a) p}

def farthest (W : Word) (r a : ℕ) :=
  sSup {b : ℕ | b ≤ W.length ∧ (shortPeriods W r a b).Nonempty}

def edge (W : Word) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => max (min W.length (edge W r k + B r)) (farthest W r (edge W r k))

def finalSeg (W : Word) (r : ℕ) := sInf {k | edge W r (k+1) = W.length}

def seg (W : Word) (r i : ℕ) :=
  sInf {k | k = finalSeg W r ∨ i < edge W r (k+1)}

def cycleLen (W : Word) (r k : ℕ) :=
  sInf (shortPeriods W r (edge W r k) (edge W r (k+1)))

def partitionGrid (W : Word) (r : ℕ) : Grid :=
  ⟨seg W r, fun i => edge W r (seg W r i), fun i => edge W r (seg W r i + 1),
    fun i => cycleLen W r (seg W r i)⟩

end EditRadius

open EditRadius

namespace EditRadiusChallenge

open Finset

theorem free_window (M : Finset ℕ) (w n : ℕ) (pos : 0 < w) (h : M.card < n) :
    ∃ j < n, ∀ b ∈ M, b < j*w ∨ (j+1)*w ≤ b := by
  sorry

theorem zero_displacement (f : ℕ → ℕ) (a b l D : ℕ) (lo : a ≤ b+D) (hi : b ≤ a+D)
    (aper : ∀ p, 0 < p → p ≤ D → ¬windowPeriod f a l p)
    (matchRun : ∀ i < l, f (a+i) = f (b+i)) : a = b := by
  sorry

theorem period_cut (f : ℕ → ℕ) (a b p : ℕ) (cyc : primitivePeriod f p)
    (matchRun : ∀ i < 2*p, f (a+i) = f (b+i)) :
    ∃ j < p, (a+j)%p = 0 ∧ (b+j)%p = 0 := by
  sorry

theorem slide_cost {n a : ℕ} {u s t x : Word} (h : Slides u a a n s t x) : Path n t x := by
  sorry

theorem transport_cost {n : ℕ} {s t x : Word} (h : transport n s t x) : Path n t x := by
  sorry

theorem median_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, choiceBudget k V G l x := by
  sorry

theorem median_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    l = k+1 ∧ ∀ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) ≤ k+1 := by
  sorry

theorem distinct_rows (m : ℕ) (h : 3 ≤ m) (r s : Row)
    (same : ∀ i < m, rowText r i = rowText s i) : r = s := by
  sorry

theorem exact_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    ∃ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) = k+1 := by
  sorry

theorem lev_iff (s t : Word) (n : ℕ) : lev s t ≤ n ↔ Path n s t := by
  sorry

theorem length_tight (s t : Word) :
    s.length + lev s t = t.length ↔ s.Sublist t := by
  sorry

theorem matching_distance (code : Letter → ℕ) (inj : Function.Injective code)
    (l m : ℕ) (x y : Text) :
    edit l m x y = lev (spell code l x) (spell code m y) := by
  sorry

theorem choice_count (k : ℕ) (V : Finset ℕ) (G : Edges) (f : ℕ → ℕ)
    (hf : assignment (k+1) V f) :
    ballCount (k+1) (k+1) (choiceText f) (instanceRows k V G) =
      (k+1)*multiplicity (k+1) (edgeList k V G) + earned (edgeList k V G) f := by
  sorry

theorem discard_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k)
    (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, enoughRows k V G ≤ ballCount l (k+1) x (instanceRows k V G) := by
  sorry

theorem diameter_bound {I : Type} [Fintype I] [Nonempty I] (T : I → Word) (d : ℕ)
    (diam : ∀ i j, lev (T i) (T j) ≤ d) (x : Word)
    (opt : ∀ y, ∑ i, lev x (T i) ≤ ∑ i, lev y (T i)) :
    ∀ i, lev x (T i) ≤ 2*d := by
  sorry

theorem group_support {I : Type} [Fintype I] (T : I → Word) (x y : Word)
    (opt : ∀ z, ∑ i, lev x (T i) ≤ ∑ i, lev z (T i))
    (A : Finset I) (g : ℕ) (pos : 0 < g) (cost : lev x y ≤ g)
    (far : ∀ i ∉ A, lev y (T i) + g ≤ lev x (T i)) :
    Fintype.card I ≤ 2*A.card := by
  sorry

theorem heavy_bound {I K : Type} [Fintype I] [DecidableEq K] (S : Finset I)
    (hn : S.Nonempty) (near : I → Finset K) (N : ℕ)
    (freq : ∀ i ∈ S, (near i).card ≤ N) (b : ℕ) (A : Finset K)
    (heavy : ∀ a ∈ A, S.card ≤ b * (S.filter fun i => a ∈ near i).card) :
    A.card ≤ b*N := by
  sorry

theorem adjacent_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E) :
    ∃ w : Count E → ℕ, mass w = p ∧
      ∀ c : Count E, bill w (sep p c) = p * Nat.dist (p*c.val) l := by
  sorry

theorem extreme_weights (E p l : ℕ) (hp : 0 < p) (g : Count E → ℕ)
    (hg : g 0 = l) :
    ∃ w, sideLaw p l g w := by
  sorry

theorem combine_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E)
    (g : Count E → ℕ) (hg : g 0 = l)
    (len : ∀ c, Nat.dist (p*c.val) l ≤ g c) :
    ∃ w, rounds (sep p) g w ∧ mass w ≤ 2*p^2*(E+1)^2 := by
  sorry

theorem power_weights (A U : Word) (E : ℕ) (hu : 0 < U.length)
    (len : A.length ≤ U.length*E) :
    ∃ w : Count E → ℕ,
      rounds (sep U.length) (fun c => lev A (copies U c.val)) w ∧
      mass w ≤ 2*U.length^2*(E+1)^2 := by
  sorry

theorem pair_count (k : ℕ) : (pairsOf k).card = k.choose 2 := by
  sorry

theorem clique_iff (k : ℕ) (V : Finset ℕ) (G : Edges)
    (symm : ∀ i j, (i,j) ∈ G → (j,i) ∈ G)
    (irref : ∀ i, (i,i) ∉ G) :
    picked k V G ↔
      ∃ S ⊆ V, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i,j) ∈ G := by
  sorry

theorem joint_weights {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι]
    (d : ι → A → A → ℕ) (g w : ι → A → ℕ)
    (h : ∀ i, rounds (d i) (g i) (w i)) :
    mass (jointMass w) = ∏ i, mass (w i) ∧
    rounds (travel d) (penalty g) (jointMass w) := by
  sorry

theorem same_cost {A : Type} [Fintype A] [Nonempty A] (Z : A → Word)
    (d : A → A → ℕ) (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T Y : Word) (placement : ∀ c, lev Y (Z c) ≤ g c) :
    let B := upperCost Z g T
    let M := bill w (fun e => lev T (Z e))
    lev T Y ≤ B ∧ M ≤ mass w * B ∧
      (M = mass w * B → lev T Y = B) := by
  sorry

theorem median_pivot {A I K : Type} [Fintype A] [Nonempty A] [Fintype I]
    [DecidableEq K] (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (X : Word) (placement : ∀ c, lev X (Z c) ≤ g c)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y)
    (C Q r : ℕ) (hg : ∀ c, g c ≤ C) (hw : mass w ≤ Q)
    (keys : I → Finset K) (parts : Finset K) (size : parts.card ≤ r)
    (exactAway : ∀ i, Disjoint parts (keys i) → upperCost Z g (T i) ≤ lev (T i) X)
    (hn : (activeRows Z g w T).Nonempty) :
    ∃ a ∈ parts,
      (activeRows Z g w T).card ≤
        2*C*Q*r*((activeRows Z g w T).filter fun i => a ∈ keys i).card := by
  sorry

theorem no_signal {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    (Z : A → Word) (d : A → A → ℕ)
    (g w : A → ℕ) (law : rounds d g w)
    (near : ∀ c e, lev (Z c) (Z e) ≤ d c e)
    (T : I → Word) (he : activeRows Z g w T = ∅) (X Y : Word)
    (px : ∀ c, lev X (Z c) ≤ g c) (py : ∀ c, lev Y (Z c) ≤ g c) :
    ∀ i, lev (T i) X = lev (T i) Y := by
  sorry

theorem legal_sound (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    Path s.length W (write i W s) ∧
    (inside A W → inside A (write i W s)) := by
  sorry

theorem legal_complete (W X : Word) (i : ℕ) (A : Finset ℕ) (ha : inside A X) :
    ∃ s, legal (i+W.length) A i s ∧ write i W s = X ∧ s.length = lev W X := by
  sorry

theorem census_length (W : Word) (i : ℕ) (A : Finset ℕ) (s : List Event)
    (h : legal (i+W.length) A i s) :
    (write i W s).length + (s.filter Event.read).length =
      W.length + (s.filter fun a => a.emit.isSome).length := by
  sorry

theorem layer_spec (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (K : Finset Key) (xs : List (Shape r)) :
    layer P r W A K 0 none xs ↔
      ∃ s, legal W.length A 0 s ∧ profile P r W none s = xs ∧
        K ⊆ traceKeys P 0 s := by
  sorry

theorem equal_output_length (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (s t : List Event) (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hp : profile P r W none s = profile P r W none t) :
    (write 0 W s).length = (write 0 W t).length := by
  sorry

theorem profile_count (r : ℕ) :
    Fintype.card (Shape r) = 4*(radix r)^7 := by
  sorry

theorem key_count (P : Grid) (j : ℕ) (s : List Event) :
    (traceKeys P j s).card ≤ 3*s.length := by
  sorry

theorem query_count (P : Grid) (r : ℕ) (s : List Event) (hs : s.length ≤ 2*r) :
    (query P r s).card ≤ querySize r := by
  sorry

theorem scs_cap (F : List Word) (L : ℕ) (h : ∀ v ∈ F, v.length ≤ L) :
    (∃ y : Word, y.length ≤ L ∧ ∀ v ∈ F, v.Sublist y) ↔
      ∃ y : Word, y.length = L ∧ ∀ v ∈ F, lev v y ≤ L-v.length := by
  sorry

theorem lcs_cap (F : List Word) (L : ℕ) (h : ∀ v ∈ F, L ≤ v.length) :
    (∃ y : Word, L ≤ y.length ∧ ∀ v ∈ F, y.Sublist v) ↔
      ∃ y : Word, y.length = L ∧ ∀ v ∈ F, lev v y ≤ v.length-L := by
  sorry

theorem reach {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (K : Finset κ) (ok : Finset κ → Prop) (d : ℕ) (bound : K.card ≤ d)
    (progress : ∀ J ⊆ K, ok J ∨ ∃ a ∈ moves J, a ∈ K ∧ a ∉ J) :
    ∃ J ∈ visits moves d ∅, ok J := by
  sorry

theorem visits_bound {κ : Type} [DecidableEq κ] (moves : Finset κ → Finset κ)
    (B : ℕ) (arity : ∀ J, (moves J).card ≤ B) (d : ℕ) (J : Finset κ) :
    (visits moves d J).card ≤ (B+1)^d := by
  sorry

theorem codes_bound (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) :
    (codes α d).card ≤ (Fintype.card α + 1)^d := by
  sorry

theorem advice_count {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (xs : List (Shape r)) (J : Finset Key) :
    (advice T b t P r W A xs J).card ≤ (t+1)*querySize r := by
  sorry

theorem preserves_budget (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (X : Word) (hx : inside A X) (hc : cuts P r W A X) (s y : List Event)
    (hs : legal W.length A 0 s) (hopt : s.length = lev W (write 0 W s)) (hlen : s.length ≤ r)
    (hy : legal W.length A 0 y) (hp : profile P r W none s = profile P r W none y)
    (hk : traceKeys P 0 s ∩ view P r W A X ⊆ traceKeys P 0 y)
    (d : ℕ) (hd : d ≤ r) (he : lev (write 0 W s) X ≤ d) :
    lev (write 0 W y) X ≤ d := by
  sorry

theorem finds_profile {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (hc : ∀ i, cuts P r W A (T i))
    (s : List Event) (hs : legal W.length A 0 s) (hopt : s.length = lev W (write 0 W s))
    (hlen : s.length ≤ r) (hl : lengthOK (write 0 W s).length)
    (he : (failed T b (write 0 W s)).card ≤ t) :
    accepts T b t P r W A lengthOK := by
  sorry

theorem center_search {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (ha : A.Nonempty) (hw : inside A W) (hc : ∀ i, cuts P r W A (T i)) :
    accepts T b t P r W A lengthOK ↔
      ∃ X, lev W X ≤ r ∧ lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

theorem center_any {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (P : I → Grid) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (ha : A.Nonempty) (hc : ∀ i j, cuts (P i) r (T i) A (T j))
    (C : Finset I) (hcand : t < C.card) :
    (∃ i ∈ C, accepts T b t (P i) r (T i) A lengthOK) ↔
      ∃ X, lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

theorem arrange {q : ℕ} (U A : Fin q → Word) (E : ℕ) (X : Word)
    (Z : (Fin q → ℕ) → Word) (h : Layout U A univ X Z) :
    (∀ c, lev X (restrictTo Z E c) ≤ penalty (gapFee U A E) c) ∧
    (∀ c e, lev (restrictTo Z E c) (restrictTo Z E e) ≤ travel (jump U E) c e) := by
  sorry

theorem clean_bound {I K : Type} (N : Node I K) (D E r : ℕ)
    (hf : fits N.U N.A D E r) (X T : Word) (h : cleanRow N X T r) :
    upperCost (restrictTo N.Z E) (penalty (gapFee N.U N.A E)) T ≤ lev T X := by
  sorry

theorem node_law {q : ℕ} (U A : Fin q → Word) (D E r : ℕ) (hf : fits U A D E r) :
    rule U A D E r (weight U A D E r) ∧
    ∀ c, penalty (gapFee U A E) c ≤ maxFee D E r := by
  sorry

theorem locate_bound {I K : Type} [Fintype I] [DecidableEq K] (N : Finset K → Node I K)
    (T : I → Word) (D E r L : ℕ) (freq : ∀ J i, ((N J).hits i).card ≤ L) (J : Finset K) :
    (locate N T D E r J).card ≤ divisor D E r * L := by
  sorry

theorem median_search {I K : Type} [Fintype I] [DecidableEq K] (N : Finset K → Node I K)
    (T : I → Word) (D E r : ℕ) (X : Word)
    (opt : ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y) (F : Finset K) (size : F.card ≤ r)
    (hf : ∀ J ⊆ F, fits (N J).U (N J).A D E r)
    (hx : ∀ J ⊆ F, Layout (N J).U (N J).A univ X (N J).Z)
    (hy : ∀ J ⊆ F, Layout (N J).U (N J).A univ (N J).Y (N J).Z)
    (ha : ∀ J ⊆ F, ∀ i, Disjoint (F \ J) ((N J).hits i) → cleanRow (N J) X (T i) r) :
    ∃ J ∈ visits (locate N T D E r) r ∅, ∀ Y, ∑ i, lev (T i) (N J).Y ≤ ∑ i, lev (T i) Y := by
  sorry

theorem edge_last (W : Word) (r : ℕ) : edge W r (finalSeg W r + 1) = W.length := by
  sorry

theorem edge_step {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    edge W r k + B r ≤ edge W r (k+1) := by
  sorry

theorem edge_pair {W : Word} {r k : ℕ} (h : k < finalSeg W r) :
    ∀ p, 0 < p → p ≤ D r →
      ¬windowPeriod (glyph W) (edge W r k) (edge W r (k+2)-edge W r k) p := by
  sorry

theorem cycle_spec {W : Word} {r k : ℕ} (h : edge W r k + B r < edge W r (k+1)) :
    cycleLen W r k ∈ shortPeriods W r (edge W r k) (edge W r (k+1)) := by
  sorry

theorem erase_span {W : Word} {A : Finset ℕ} {l m u z : List Event} {r a b : ℕ}
    (hs : legal W.length A 0 (l++m++u)) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (ab : a ≤ b) (last : b ≤ finalSeg W r)
    (left : ∀ e ∈ l, seg W r e.pos + G r < a)
    (mid : ∀ e ∈ m, a ≤ seg W r e.pos ∧ seg W r e.pos ≤ b)
    (right : ∀ e ∈ u, b + G r < seg W r e.pos)
    (away : ∀ e ∈ z, seg W r e.pos + G r < a ∨ b + G r < seg W r e.pos)
    (opt : (l++m++u).length = lev W (write 0 W (l++m++u)))
    (size : (l++m++u).length ≤ r) (d : lev (write 0 W (l++m++u)) (write 0 W z) ≤ r) :
    lev (write 0 W (l++u)) (write 0 W z) + m.length ≤
    lev (write 0 W (l++m++u)) (write 0 W z) := by
  sorry

end EditRadiusChallenge
