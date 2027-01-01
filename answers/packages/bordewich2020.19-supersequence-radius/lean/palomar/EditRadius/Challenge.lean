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

def copies (u : Word) (j : ℕ) := (List.replicate j u).flatten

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

def transfers (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (X : Word) :=
  ∀ s t z, legal W.length A 0 s → s.length = lev W (write 0 W s) → s.length ≤ r →
    legal W.length A 0 t → optimumScript W X A z → z.length ≤ 2*r →
    profile P r W none s = profile P r W none t →
    traceKeys P 0 s ∩ query P r z ⊆ traceKeys P 0 t →
    ∀ b ≤ r, Path b (write 0 W s) X → Path b (write 0 W t) X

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

def searches {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (C : Finset I) :=
  ∃ i ∈ C, accepts T b t (partitionGrid (T i) r) r (T i) A lengthOK

def centerWork {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (C : Finset I) :=
  ∑ i ∈ C, ∑ xs ∈ codes (Shape r) r,
    (visits (advice T b t (partitionGrid (T i) r) r (T i) A xs) (3*r) ∅).card

/-! ### Eligible segments for the minimum sum problem -/

def minimumSum {I : Type} [Fintype I] (T : I → Word) (X : Word) :=
  ∀ Y, ∑ i, lev (T i) X ≤ ∑ i, lev (T i) Y

open scoped Classical in
def shortTrace (W : Word) (A : Finset ℕ) (X : Word) :=
  if h : ∃ s, optimumScript W X A s then h.choose else []

def segmentReach (r : ℕ) := 4*G r*r+2*G r

def bySegment (W : Word) (r : ℕ) (s : List Event) :=
  s.toFinset.biUnion fun e => around (seg W r e.pos) (segmentReach r)

def eligibleSegments {I : Type} [Fintype I] (W : Word) (r : ℕ) (z : I → List Event) :=
  candidates univ (fun i => bySegment W r (z i)) 2

def segmentBound (r : ℕ) := 2*(r*(2*segmentReach r+1))

/-! ### Ordered replacements of anchor intervals -/

def listsOf {α : Type} [DecidableEq α] (alphabet : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | d+1 => insert [] ((alphabet ×ˢ listsOf alphabet d).image fun (a,x) => a :: x)

def slotLimit (r : ℕ) := 6*H r*r+4*H r+2*D r+r
def endMargin (r : ℕ) := 3*H r+6*H r*r
def exponentLimit (r : ℕ) := slotLimit r + r

structure Slot where
  mobile : Bool
  address : ℕ
  width : ℕ
  value : Word
deriving DecidableEq, Inhabited

def labels (W : Word) (r : ℕ) (K : Finset ℕ) :=
  K.biUnion fun k => insert (true,k) (((around (edge W r k) (endMargin r)) ∪
    (around (edge W r (k+1)) (endMargin r))).image fun i => (false,i))

def slotsOf (W : Word) (r : ℕ) (K A : Finset ℕ) :=
  (labels W r K ×ˢ (range (slotLimit r+1) ×ˢ listsOf A (slotLimit r))).image
    fun x => Slot.mk x.1.1 x.1.2 x.2.1 x.2.2

def templateBound (r a : ℕ) :=
  (segmentBound r*(2*(2*endMargin r+1)+1)*((slotLimit r+1)*(a+1)^slotLimit r)+1)^r

abbrev Start := ℕ × ℕ

def startKeys : List ℕ → Finset Start
  | [] => ∅
  | x::xs => insert (xs.length,x) (startKeys xs)

def hitsAt (r : ℕ) (s : List Event) :=
  range r ×ˢ (s.toFinset.biUnion fun e => around e.pos (slotLimit r+D r))

def hitBound (r : ℕ) := r*(r*(2*(slotLimit r+D r)+1))

def sl (W : Word) (i j : ℕ) : Word := (W.take j).drop i

def canStart (W : Word) (r : ℕ) (s : Slot) (x : ℕ) :=
  x+s.width ≤ W.length ∧
    if s.mobile then
      let a := edge W r s.address
      let b := edge W r (s.address+1)
      let p := cycleLen W r s.address
      p ∈ shortPeriods W r a b ∧ a+p ≤ b ∧ a ≤ x ∧ x+s.width ≤ b ∧
        (x-a)%p = 0 ∧ (x+s.width-a)%p = 0
    else x = s.address

def allowedStart (W : Word) (r : ℕ) (J : Finset Start) (i k : ℕ) (s : Slot) (x : ℕ) :=
  i ≤ x ∧ canStart W r s x ∧ ∀ y, (k,y) ∈ J → x = y

def placed (W : Word) (r : ℕ) (J : Finset Start) :
    ℕ → List Slot → List ℕ → Prop
  | i, [], [] => i ≤ W.length
  | i, s::ss, x::xs => allowedStart W r J i ss.length s x ∧
      placed W r J (x+s.width) ss xs
  | _, _, _ => False

open scoped Classical in
def greedy (W : Word) (r : ℕ) (J : Finset Start) : ℕ → List Slot → Option (List ℕ)
  | i, [] => if i ≤ W.length then some [] else none
  | i, s::ss =>
    if (∃ x, allowedStart W r J i ss.length s x) then
      let x := sInf {x | allowedStart W r J i ss.length s x}
      (greedy W r J (x+s.width) ss).map (x :: ·)
    else none

def inst (W : Word) : ℕ → List Slot → List ℕ → Word
  | i, [], _ => W.drop i
  | i, s::ss, x::xs => sl W i x ++ s.value ++ inst W (x+s.width) ss xs
  | _, _, _ => []

def motif (W : Word) (r k : ℕ) :=
  sl W (edge W r k) (edge W r k + cycleLen W r k)

/-! ### Pure powers in unprescribed slots -/

def freeAt (J : Finset Start) (k : ℕ) (s : Slot) :=
  s.mobile = true ∧ ∀ x, (k,x) ∉ J

open scoped Classical in
def periodAt (W : Word) (r : ℕ) (J : Finset Start) (k : ℕ) (s : Slot) : Word :=
  if freeAt J k s then motif W r s.address else [0]

open scoped Classical in
def valueAt (J : Finset Start) (k : ℕ) (s : Slot) : Word :=
  if freeAt J k s then s.value else []

open scoped Classical in
def pureSlot (W : Word) (r : ℕ) (J : Finset Start) (k : ℕ) (s : Slot) (c : ℕ) :=
  copies (periodAt W r J k s) c ++ if freeAt J k s then [] else s.value

def draw (W : Word) (r : ℕ) (J : Finset Start) (c : ℕ → ℕ) :
    ℕ → List Slot → List ℕ → Word
  | i, [], _ => W.drop i
  | i, s::ss, x::xs => sl W i x ++ pureSlot W r J ss.length s (c ss.length) ++
      draw W r J c (x+s.width) ss xs
  | _, _, _ => []

def lookupSlot (ss : List Slot) (k : ℕ) := ss.reverse[k]?.getD default
def extendCounts {q : ℕ} (c : Fin q → ℕ) (k : ℕ) := if h : k < q then c ⟨k,h⟩ else 0

def nodeFor {I : Type} (W : Word) (r : ℕ) (z : I → List Event)
    (ss : List Slot) (J : Finset Start) : Node I Start :=
  let xs := (greedy W r J 0 ss).getD []
  ⟨ss.length, fun i => periodAt W r J i.val (lookupSlot ss i.val),
    fun i => valueAt J i.val (lookupSlot ss i.val),
    fun c => draw W r J (extendCounts c) 0 ss xs, inst W 0 ss xs, fun i => hitsAt r (z i)⟩

/-! ### Search for a minimum sum word -/

def templates {I : Type} [Fintype I] (W : Word) (T : I → Word) (A : Finset ℕ) (r : ℕ) :=
  listsOf (slotsOf W r (eligibleSegments W r (fun i => shortTrace W A (T i))) A) r

def medVisits {I : Type} [Fintype I] (W : Word) (T : I → Word) (A : Finset ℕ) (r : ℕ)
    (ss : List Slot) :=
  let N := nodeFor W r (fun i => shortTrace W A (T i)) ss
  visits (locate N T (D r) (exponentLimit r) r) r ∅

def medCandidates {I : Type} [Fintype I] (W : Word) (T : I → Word) (A : Finset ℕ) (r : ℕ) :=
  (templates W T A r).biUnion fun ss => (medVisits W T A r ss).image fun J =>
    (nodeFor W r (fun i => shortTrace W A (T i)) ss J).Y

def medWork {I : Type} [Fintype I] (W : Word) (T : I → Word) (A : Finset ℕ) (r : ℕ) :=
  ∑ ss ∈ templates W T A r, (medVisits W T A r ss).card

def medBound (r a : ℕ) :=
  templateBound r a * (divisor (D r) (exponentLimit r) r * hitBound r + 1)^r

/-! ### Clique instances as words -/

def number := Denumerable.eqv Letter

def inputWords (k : ℕ) (V : Finset ℕ) (G : Edges) (i : instanceRows k V G) :=
  spell number (k+1) (rowText i.val)

def costBound (k : ℕ) (V : Finset ℕ) (G : Edges) :=
  (instanceRows k V G).card*(k+1) - enoughRows k V G

def omissions (k : ℕ) (V : Finset ℕ) (G : Edges) :=
  (instanceRows k V G).card - enoughRows k V G

end EditRadius

open EditRadius

namespace EditRadiusChallenge

open Finset

theorem zero_displacement (f : ℕ → ℕ) (a b l D : ℕ) (lo : a ≤ b+D) (hi : b ≤ a+D)
    (aper : ∀ p, 0 < p → p ≤ D → ¬windowPeriod f a l p)
    (matchRun : ∀ i < l, f (a+i) = f (b+i)) : a = b := by
  sorry

theorem period_cut (f : ℕ → ℕ) (a b p : ℕ) (cyc : primitivePeriod f p)
    (matchRun : ∀ i < 2*p, f (a+i) = f (b+i)) :
    ∃ j < p, (a+j)%p = 0 ∧ (b+j)%p = 0 := by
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

theorem transfer_distance {W : Word} {A : Finset ℕ} {r : ℕ} {s t z : List Event}
    (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (opt : s.length = lev W (write 0 W s)) (size : s.length ≤ r)
    (hp : profile (partitionGrid W r) r W none s = profile (partitionGrid W r) r W none t)
    (hk : traceKeys (partitionGrid W r) 0 s ∩ query (partitionGrid W r) r z ⊆
      traceKeys (partitionGrid W r) 0 t)
    (d : lev (write 0 W s) (write 0 W z) ≤ r) :
    lev (write 0 W t) (write 0 W z) ≤ lev (write 0 W s) (write 0 W z) := by
  sorry

theorem center_nodes {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (C : Finset I) :
    centerWork T b t r A C ≤ C.card*(4*(radix r)^7+1)^r*((t+1)*querySize r+1)^(3*r) := by
  sorry

theorem center_iff {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

theorem center_alphabet {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, inside A X ∧ lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

theorem minimum_exists {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ)
    (ha : A.Nonempty) (insideT : ∀ i, inside A (T i)) :
    ∃ X, inside A X ∧ minimumSum T X := by
  sorry

theorem eligible_count {I : Type} [Fintype I] [Nonempty I] (W : Word) (r : ℕ)
    (z : I → List Event) (sz : ∀ i, (z i).length ≤ r) :
    (eligibleSegments W r z).card ≤ segmentBound r := by
  sorry

theorem median_segments {I : Type} [Fintype I] [Nonempty I] {W X : Word} {T : I → Word}
    {A : Finset ℕ} {r : ℕ} {s : List Event} {z : I → List Event}
    (opt : minimumSum T X) (dist : ∀ i, lev (T i) X ≤ r)
    (hs : optimumScript W X A s) (size : s.length ≤ r)
    (hz : ∀ i, optimumScript W (T i) A (z i)) (sz : ∀ i, (z i).length ≤ 2*r) :
    ∀ e ∈ s, seg W r e.pos ∈ eligibleSegments W r z := by
  sorry

theorem template_bound (W : Word) (r : ℕ) (K A : Finset ℕ) (hk : K.card ≤ segmentBound r) :
    (listsOf (slotsOf W r K A) r).card ≤ templateBound r A.card := by
  sorry

theorem hits_count (r : ℕ) (z : List Event) (hz : z.length ≤ r) :
    (hitsAt r z).card ≤ hitBound r := by
  sorry

theorem greedy_sound {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : greedy W r J i ss = some xs) : placed W r J i ss xs := by
  sorry

theorem greedy_complete {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) : ∃ ys, greedy W r J i ss = some ys := by
  sorry

theorem median_nodes {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (insideT : ∀ i, inside A (T i)) (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    (medCandidates (T i₀) T A (2*d)).card ≤ medWork (T i₀) T A (2*d) ∧
    medWork (T i₀) T A (2*d) ≤ medBound (2*d) A.card := by
  sorry

theorem candidates_inside {I : Type} [Fintype I] {W : Word} {T : I → Word} {A : Finset ℕ}
    {r : ℕ} {X : Word} (hw : inside A W) (mem : X ∈ medCandidates W T A r) :
    inside A X := by
  sorry

theorem find_median {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I) (d : ℕ)
    (ha : A.Nonempty) (insideT : ∀ i, inside A (T i))
    (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    ∃ X ∈ medCandidates (T i₀) T A (2*d), inside A X ∧ minimumSum T X := by
  sorry

theorem budget_fits (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    enoughRows k V G ≤ (instanceRows k V G).card := by
  sorry

theorem hard_shape (k : ℕ) (V : Finset ℕ) (G : Edges) (hk : 2 ≤ k) :
    Function.Injective (inputWords k V G) ∧ (∀ i, (inputWords k V G i).length = k+1) ∧
    (∀ i j, lev (inputWords k V G i) (inputWords k V G j) ≤ k+1) ∧
    ∃ i j, lev (inputWords k V G i) (inputWords k V G j) = k+1 := by
  sorry

theorem all_medians (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (X : Word) (opt : minimumSum (inputWords k V G) X) :
    X.length = k+1 ∧ (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∃ i, lev X (inputWords k V G i) = k+1 := by
  sorry

theorem clique_median (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  sorry

theorem clique_constrained (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ X, (∀ i, lev X (inputWords k V G i) ≤ k+1) ∧
      ∑ i, lev (inputWords k V G i) X ≤ costBound k V G := by
  sorry

theorem clique_outliers (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) (hk : 2 ≤ k) :
    picked k V G ↔ ∃ X, (failed (inputWords k V G) (fun _ => k) X).card ≤ omissions k V G := by
  sorry

theorem supersequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, (T i).length ≤ L) (hi : ∀ i, L - (T i).length ≤ r) :
    searches T (fun i => L - (T i).length) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ X.length ≤ L ∧ ∀ i, (T i).Sublist X := by
  sorry

theorem subsequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, L ≤ (T i).length) (hi : ∀ i, (T i).length - L ≤ r) :
    searches T (fun i => (T i).length - L) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ L ≤ X.length ∧ ∀ i, X.Sublist (T i) := by
  sorry

theorem disjoint_reps {I K : Type} [DecidableEq K] (F : Finset I) (L : I → Finset K)
    (b d : ℕ) (size : ∀ i ∈ F, (L i).card ≤ b) :
    ∃ S ⊆ F, S.card ≤ (1+b*d)^b ∧ ∀ Q : Finset K, Q.card ≤ d →
      (∃ i ∈ F, Disjoint (L i) Q) → ∃ j ∈ S, Disjoint (L j) Q := by
  sorry

end EditRadiusChallenge
