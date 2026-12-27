module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace Rates

abbrev Word (A : Type) := List A
abbrev Series (A : Type) := Word A → ℝ

structure Params (A : Type) where
  Q : A → A → ℝ
  death : A → ℝ
  birth : ℝ
  composition : A → ℝ

def Params.Valid {A : Type} [Fintype A] (p : Params A) : Prop :=
  (∀ a b, a ≠ b → 0 ≤ p.Q a b) ∧ (∀ a, ∑ b, p.Q a b = 0) ∧
  (∀ a, 0 ≤ p.death a) ∧ 0 ≤ p.birth ∧
  (∀ a, 0 ≤ p.composition a) ∧ (∑ a, p.composition a) = 1

def Params.stationary {A : Type} [Fintype A] (p : Params A) : Prop :=
  ∀ b, ∑ a, p.composition a * p.Q a b = 0

noncomputable def augmented {A : Type} [DecidableEq A] (p : Params A) :
    Matrix (Option A) (Option A) ℝ
  | some a, some b => p.Q a b - if a = b then p.death a else 0
  | some a, none => p.death a
  | none, some b => p.birth * p.composition b
  | none, none => -p.birth

noncomputable def columnP {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (t : ℝ) : Matrix (Option A) (Option A) ℝ :=
  NormedSpace.exp (t • augmented p)

def splits {A : Type} (w : Word A) : List (Word A × Word A) :=
  (List.range (w.length + 1)).map fun i => (w.take i, w.drop i)

noncomputable def convolution {A : Type} (f g : Series A) : Series A := fun w =>
  ((splits w).map fun (u, v) => f u * g v).sum

noncomputable def point {A : Type} [DecidableEq A] (x : Word A) : Series A :=
  fun w => if w = x then 1 else 0

noncomputable def convolveAll {A : Type} [DecidableEq A]
    (laws : List (Series A)) : Series A :=
  laws.foldr convolution (point [])

noncomputable def endpoint {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (t : ℝ) (x : Word A) : Series A :=
  let P := columnP p t
  let stay := P none none
  let insertion : Series A := fun w => stay * (w.map fun a => P none (some a)).prod
  let ancestor : A → Series A := fun a w =>
    match w with
    | [] => P (some a) none
    | [b] => P (some a) (some b)
    | _ => 0
  convolveAll (insertion :: x.flatMap fun a => [ancestor a, insertion])

def Markov {A : Type} (K : Word A → Series A) : Prop :=
  ∀ x, (∀ y, 0 ≤ K x y) ∧ (∑' y, K x y) = 1

def TimeSemigroup {A : Type} (K : ℝ → Word A → Series A) : Prop :=
  ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x y,
    K (s + t) x y = ∑' u, K s x u * K t u y

inductive Edit (A : Type) where
  | substitution (position : ℕ) (letter : A)
  | deletion (position : ℕ)
  | insertion (position : ℕ) (letter : A)
  | holding

noncomputable def letters {A : Type} [Fintype A] : List A := Finset.univ.toList

def editWord {A : Type} (w : Word A) (e : Edit A) : Word A :=
  match e with
  | .substitution i a => w.take i ++ a :: w.drop (i + 1)
  | .deletion i => w.take i ++ w.drop (i + 1)
  | .insertion i a => w.take i ++ a :: w.drop i
  | .holding => w

noncomputable def possibleEdits {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (immortal : Bool) (w : Word A) : List (Edit A × ℝ) :=
  let siteEdits := w.zipIdx.flatMap fun (a, i) =>
    (Edit.deletion i, p.death a) ::
    ((letters (A := A)).filter (fun b => decide (b ≠ a))).map fun b => (Edit.substitution i b, p.Q a b)
  let positions := if immortal then List.range (w.length + 1) else (List.range w.length).map (· + 1)
  siteEdits ++ positions.flatMap fun i =>
    (letters (A := A)).map fun b => (Edit.insertion i b, p.birth * p.composition b)

noncomputable def proposalRate {A : Type} [Fintype A] (p : Params A) (cap : ℕ) : ℝ :=
  (cap + 1 : ℝ) * p.birth + cap *
    ((letters (A := A)).map fun a => p.death a - p.Q a a).foldr max 0

noncomputable def proposals {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (immortal : Bool) (rate : ℝ) (w : Word A) : List (Edit A × ℝ) :=
  if rate = 0 then [(.holding, 1)] else
    let changes := (possibleEdits p immortal w).map fun (e, q) => (e, q / rate)
    (.holding, 1 - (changes.map Prod.snd).sum) :: changes

noncomputable def poisson (q : ℝ) (n : ℕ) : ℝ := Real.exp (-q) * q ^ n / n.factorial

noncomputable def wordHistories {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (immortal : Bool) (cap : ℕ) : ℕ → Word A → List (Word A × ℝ)
  | 0, w => if w.length ≤ cap then [(w, 1)] else []
  | n + 1, w => if w.length ≤ cap then
      (proposals p immortal (proposalRate p cap) w).flatMap fun (e, mass) =>
        (wordHistories p immortal cap n (editWord w e)).map fun (v, m) => (v, mass * m)
    else []

noncomputable def finiteWordProbability {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (immortal : Bool) (t : ℝ) (cap count : ℕ) (x y : Word A) : ℝ :=
  ((List.range (count + 1)).map fun n =>
    poisson (proposalRate p cap * t) n *
      (((wordHistories p immortal cap n x).filter fun result => decide (result.1 = y)).map Prod.snd).sum).sum

noncomputable def wordProbability {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (immortal : Bool) (t : ℝ) (x y : Word A) : ℝ :=
  sSup (Set.range fun limits : ℕ × ℕ =>
    finiteWordProbability p immortal t limits.1 limits.2 x y)

noncomputable def mortal {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (a : A) (t : ℝ) : Series A := wordProbability p false t [a]

noncomputable def immortal {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (t : ℝ) : Series A := wordProbability p true t []

noncomputable def birthMixture {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (t : ℝ) : Series A := fun w => ∑ a, p.composition a * mortal p a t w

noncomputable def mortalRhs {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (a : A) (t : ℝ) (w : Word A) : ℝ :=
  (∑ b, p.Q a b * mortal p b t w) + p.death a * (point [] w - mortal p a t w) +
    p.birth * (convolution (mortal p a t) (birthMixture p t) w - mortal p a t w)

noncomputable def immortalRhs {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (t : ℝ) (w : Word A) : ℝ :=
  p.birth * (convolution (immortal p t) (birthMixture p t) w - immortal p t w)

def Contains {A : Type} (w u : Word A) : Prop := ∃ left right, w = left ++ u ++ right

noncomputable def markedParams {A T : Type} [DecidableEq T] (p : Params A) :
    Params (A × Option T) where
  Q a b := if a.2 = b.2 then p.Q a.1 b.1 else 0
  death a := p.death a.1
  birth := p.birth
  composition a := if a.2 = none then p.composition a.1 else 0

structure Branch (A : Type) where
  parent : ℕ
  time : ℝ
  rates : Params A

structure Tree (A : Type) where
  branches : List (Branch A)
  tips : List ℕ
  rootLength : ℝ
  rootLetters : A → ℝ

def Tree.Valid {A : Type} [Fintype A] (tree : Tree A) : Prop :=
  0 ≤ tree.rootLength ∧ tree.rootLength < 1 ∧
  (∀ a, 0 ≤ tree.rootLetters a) ∧ (∑ a, tree.rootLetters a) = 1 ∧
  (∀ (edge : Branch A) (i : ℕ), tree.branches[i]? = some edge →
    edge.parent ≤ i ∧ 0 ≤ edge.time ∧ edge.rates.Valid) ∧
  (∀ i, i ∈ tree.tips ↔ i ≤ tree.branches.length ∧
    (∀ e ∈ tree.branches, e.parent ≠ i)) ∧ tree.tips.Nodup

abbrev TracedWord (A : Type) := List (A × ℕ)
abbrev Alignment (A : Type) := List (List (Option A))

structure History (A : Type) where
  nodeWords : List (TracedWord A)
  identities : List ℕ
  nextIdentity : ℕ

noncomputable def editTrace {A : Type} (history : History A) (w : TracedWord A) (e : Edit A) :
    History A × TracedWord A :=
  match e with
  | .holding => (history, w)
  | .deletion i => (history, w.take i ++ w.drop (i + 1))
  | .substitution i a =>
      match w[i]? with
      | none => (history, w)
      | some (_, ident) => (history, w.take i ++ (a, ident) :: w.drop (i + 1))
  | .insertion i a =>
      let pos := match w[i]? with
        | some (_, ident) => history.identities.idxOf ident
        | none => history.identities.length
      let ident := history.nextIdentity
      ({history with
        identities := history.identities.take pos ++ ident :: history.identities.drop pos
        nextIdentity := ident + 1}, w.take i ++ (a, ident) :: w.drop i)

noncomputable def tracedHistories {A : Type} [Fintype A] [DecidableEq A]
    (p : Params A) (cap : ℕ) : ℕ → History A → TracedWord A → List (History A × TracedWord A × ℝ)
  | 0, h, w => if w.length ≤ cap then [(h, w, 1)] else []
  | n + 1, h, w => if w.length ≤ cap then
      (proposals p true (proposalRate p cap) (w.map Prod.fst)).flatMap fun (e, mass) =>
        let (h', w') := editTrace h w e
        (tracedHistories p cap n h' w').map fun (next, out, m) => (next, out, mass * m)
    else []

noncomputable def extendHistories {A : Type} [Fintype A] [DecidableEq A]
    (cap count : ℕ) (e : Branch A) (h : History A) : List (History A × ℝ) :=
  let w := (h.nodeWords[e.parent]?).getD []
  (List.range (count + 1)).flatMap fun n =>
    (tracedHistories e.rates cap n h w).map fun (next, out, m) =>
      ({next with nodeWords := next.nodeWords ++ [out]},
        poisson (proposalRate e.rates cap * e.time) n * m)

noncomputable def allWords {A : Type} [Fintype A] : ℕ → List (Word A)
  | 0 => [[]]
  | n + 1 => (letters (A := A)).flatMap fun a => (allWords n).map (a :: ·)

noncomputable def History.alignment {A : Type} (h : History A) (tips : List ℕ) : Alignment A :=
  h.identities.filterMap fun ident =>
    let column := tips.map fun tip =>
      (((h.nodeWords[tip]?).getD []).find? fun item => item.2 == ident).map Prod.fst
    if column.any Option.isSome then some column else none

noncomputable def finiteTreeProbability {A : Type} [Fintype A] [DecidableEq A]
    (tree : Tree A) (rootCap cap : ℕ) (counts : ℕ → ℕ) (target : Alignment A) : ℝ :=
  let roots : List (History A × ℝ) := (List.range (min rootCap cap + 1)).flatMap fun n =>
    (allWords (A := A) n).map fun w =>
      (⟨[w.zipIdx], List.range n, n⟩,
       (1 - tree.rootLength) * tree.rootLength ^ n * (w.map tree.rootLetters).prod)
  let histories := tree.branches.zipIdx.foldl (fun soFar (edge, i) =>
    soFar.flatMap fun (h, mass) =>
      (extendHistories cap (counts i) edge h).map fun (next, m) => (next, mass * m)) roots
  ((histories.filter fun (h, _) => decide (h.alignment tree.tips = target)).map Prod.snd).sum

noncomputable def treeProbability {A : Type} [Fintype A] [DecidableEq A]
    (tree : Tree A) (target : Alignment A) : ℝ :=
  sSup (Set.range fun limits : ℕ × ℕ × (ℕ → ℕ) =>
    finiteTreeProbability tree limits.1 limits.2.1 limits.2.2 target)

noncomputable def pathMasses {A : Type} (tree : Tree A) : List ℝ :=
  tree.branches.foldl (fun masses edge =>
    masses ++ [(masses[edge.parent]?).getD 0 + edge.rates.birth * edge.time]) [0]

noncomputable def omissionBound {A : Type} [Fintype A]
    (tree : Tree A) (rootCap cap : ℕ) (counts : ℕ → ℕ) : ℝ :=
  tree.rootLength ^ (rootCap + 1) +
  (((pathMasses tree).drop 1).map fun total =>
    Real.exp total / ((1 - tree.rootLength) * (cap + 2 : ℝ))).sum +
  (tree.branches.zipIdx.map fun (edge, i) =>
    1 - ((List.range (counts i + 1)).map fun n =>
      poisson (proposalRate edge.rates cap * edge.time) n).sum).sum

end Rates
