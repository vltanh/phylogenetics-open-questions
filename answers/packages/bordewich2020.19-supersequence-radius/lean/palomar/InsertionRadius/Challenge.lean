module
public import Mathlib
@[expose] public noncomputable section

namespace InsertionRadius

/-- Input symbols may be indexed by natural numbers. -/
abbrev Word := List Nat
abbrev Family := List Word

def covers (f : Family) (w : Word) : Prop := ∀ t ∈ f, t.Sublist w
def feasible (f : Family) (cap : Nat) : Prop := ∃ x, x.length ≤ cap ∧ covers f x

def anchor (f : Family) : Word :=
  f.foldl (fun a t => if a.length < t.length then t else a) []

def shortestLength (f : Family) : Nat :=
  f.foldl (fun acc t => min acc t.length) (anchor f).length

/-- The reversed prefix represents the positions already consumed in the anchor.
The budget counts further W-only letters affordable after this emission. -/
def scan (budget : Nat) («prefix» : Word) (w t : Word) : List Word :=
  match w, t with
  | _, [] => []
  | [], b :: _ => [«prefix».reverse ++ [b]]
  | a :: as, b :: bs =>
    if a = b then scan budget (a :: «prefix») as bs
    else
      let here := «prefix».reverse ++ b :: a :: as
      match budget with
      | 0 => [here]
      | s+1 => here :: scan s (a :: «prefix») as (b :: bs)
termination_by w.length

def candidates (cap : Nat) (w t : Word) := scan (cap - t.length) [] w t

def missing (f : Family) (w : Word) : Option Word :=
  f.find? (fun t => decide (¬ t.Sublist w))

def visit (f : Family) (cap : Nat) : Nat → Word → Option Word
  | 0, w => if (missing f w).isNone then some w else none
  | j+1, w =>
    match missing f w with
    | none => some w
    | some t => (candidates cap w t).findSome? (visit f cap j)

def solve (f : Family) (cap : Nat) : Option Word :=
  let w := anchor f
  if cap < w.length then none else visit f cap (cap - w.length) w

/-- Number of nodes in the tree when all siblings are examined, including the root. -/
def nodes (f : Family) (cap : Nat) : Nat → Word → Nat
  | 0, _ => 1
  | j+1, w =>
    match missing f w with
    | none => 1
    | some t => 1 + ((candidates cap w t).map (nodes f cap j)).sum

def treeBound (arity depth : Nat) : Nat :=
  ((List.range (depth + 1)).map fun j => arity ^ j).sum

end InsertionRadius

namespace InsertionRadius
open Finset

variable {α β γ : Type} [DecidableEq α] [DecidableEq β]

def represents (K : α → Finset β) (d : ℕ) (F S : Finset α) :=
  ∀ t ∈ F, ∀ q : Finset β, q.card ≤ d → ∃ a ∈ S, K a ∩ q ⊆ K t

def sufficient (F S : Finset α) (accept : α → γ → Prop) :=
  ∀ x, (∀ a ∈ S, accept a x) ↔ ∀ a ∈ F, accept a x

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

/-- Consume a prefix of deletions followed by the first column emitting c. -/
inductive Emit (c : ℕ) : Word → Word → ℕ → Prop
  | gap (w : Word) : Emit c w w 1
  | head {a i} (w : Word) : (a = c ∨ 1 ≤ i) → Emit c (a::w) w i
  | skip {v w k} (a : ℕ) : Emit c v w k → Emit c (a::v) w (k+1)

/-- Bounded search from residual words and available budgets. -/
def sync {q : ℕ} (A : Finset ℕ) (v : Fin q → Word) (b : Fin q → ℕ) : ℕ → Prop
  | 0 => ∀ i, (v i).length ≤ b i
  | h+1 => (∀ i, (v i).length ≤ b i) ∨ ∃ c ∈ A, ∃ (u : Fin q → Word) (k : Fin q → ℕ),
      (∀ i, Emit c (v i) (u i) (k i) ∧ k i ≤ b i) ∧ sync A u (fun i => b i - k i) h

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

end InsertionRadius

namespace InsertionRadiusChallenge
open InsertionRadius

theorem candidate_count (cap : Nat) (w t : Word) :
    (candidates cap w t).length ≤ cap - t.length + 1 := by
  sorry

theorem candidate_insertion (cap : Nat) (w t v : Word) (hv : v ∈ candidates cap w t) :
    w.Sublist v ∧ v.length = w.length + 1 := by
  sorry

theorem preserve_witness (cap : Nat) (w t x : Word) (hw : w.Sublist x)
    (ht : t.Sublist x) (hl : x.length ≤ cap) (hm : ¬ t.Sublist w) :
    ∃ v ∈ candidates cap w t, v.Sublist x := by
  sorry

theorem decision (f : Family) (cap : Nat) :
    (solve f cap).isSome = true ↔ feasible f cap := by
  sorry

theorem returned_witness (f : Family) (cap : Nat) (x : Word) (hx : solve f cap = some x) :
    x.length ≤ cap ∧ covers f x := by
  sorry

theorem node_bound (f : Family) (cap : Nat) (h : (anchor f).length ≤ cap) :
    nodes f cap (cap - (anchor f).length) (anchor f) ≤
      treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) := by
  sorry

theorem small_obstruction (f : Family) (cap : Nat) (hn : f ≠ [])
    (hl : (anchor f).length ≤ cap) (h : ¬ feasible f cap) :
    ∃ sub : Family, sub.Sublist f ∧ ¬ feasible sub cap ∧
      sub.length ≤ 1 + treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) := by
  sorry

theorem empty_feasible (cap : Nat) : feasible [] cap := by
  sorry

theorem representative {α β γ : Type} [DecidableEq α] [DecidableEq β]
    (F : Finset α) {δ : Type} [DecidableEq δ] (profile : α → δ)
    (K : α → Finset β) (q : γ → Finset β) (accept : α → γ → Prop) (b d : ℕ)
    (bk : ∀ t ∈ F, (K t).card ≤ b) (dq : ∀ x, (q x).card ≤ d)
    (transfer : ∀ x, ∀ s ∈ F, ∀ t ∈ F, profile s = profile t →
      K s ∩ q x ⊆ K t → accept s x → accept t x) :
    ∃ S ⊆ F, S.card ≤ (F.image profile).card * treeBound b d ∧ sufficient F S accept := by sorry

theorem free_window (M : Finset ℕ) (w n : ℕ) (pos : 0 < w) (h : M.card < n) :
    ∃ j < n, ∀ b ∈ M, b < j*w ∨ (j+1)*w ≤ b := by sorry

theorem zero_displacement (f : ℕ → ℕ) (a b l D : ℕ) (lo : a ≤ b+D) (hi : b ≤ a+D)
    (aper : ∀ p, 0 < p → p ≤ D → ¬windowPeriod f a l p)
    (matchRun : ∀ i < l, f (a+i) = f (b+i)) : a = b := by sorry

theorem period_cut (f : ℕ → ℕ) (a b p : ℕ) (cyc : primitivePeriod f p)
    (matchRun : ∀ i < 2*p, f (a+i) = f (b+i)) :
    ∃ j < p, (a+j)%p = 0 ∧ (b+j)%p = 0 := by sorry

theorem slide_cost {u s t x : Word} {a n : ℕ} (h : Slides u a a n s t x) : Path n t x := by sorry

theorem transport_cost {s t x : Word} {n : ℕ} (h : transport n s t x) : Path n t x := by sorry

theorem center_sample {β δ : Type} [DecidableEq β] [DecidableEq δ]
    (F : Finset Word) (w : Word) (hw : w ∈ F) (r : ℕ) (profile : Word → δ)
    (K : Word → Finset β) (q : Word → Finset β) (b d : ℕ)
    (bk : ∀ t ∈ F, (K t).card ≤ b) (dq : ∀ x, (q x).card ≤ d)
    (cuts : ∀ x, Path r w x → ∀ s ∈ F, ∀ t ∈ F, profile s = profile t →
      K s ∩ q x ⊆ K t → Path r s x → transport r s t x) :
    ∃ S ⊆ F, S.card ≤ (F.image profile).card * treeBound b d + 1 ∧ sufficient F S (Path r) := by sorry

theorem sync_spec {q : ℕ} (A : Finset ℕ) (v : Fin q → Word) (b : Fin q → ℕ) (h : ℕ) :
    sync A v b h ↔ ∃ x : Word, x.length ≤ h ∧ (∀ a ∈ x, a ∈ A) ∧ ∀ i, Path (b i) (v i) x := by sorry

theorem center_decision {q : ℕ} (A : Finset ℕ) (ha : A.Nonempty) (v : Fin q → Word)
    (inside : ∀ i, ∀ c ∈ v i, c ∈ A) (w : Fin q) (r : ℕ) :
    sync A v (fun _ => r) ((v w).length+r) ↔ ∃ x, ∀ i, Path r (v i) x := by sorry

theorem choice_price {k : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}
    (G : Edges) (h : assignment (k+1) V f) :
    priced (k+1) (k+1) (choiceText f) (instanceRows k V G) +
      ((k+1)*multiplicity (k+1) (edgeList k V G) + earned (edgeList k V G) f) =
      (instanceRows k V G).card*(k+1) := by sorry

theorem force_code {k l : ℕ} {V : Finset ℕ} {G : Edges} {x : Text} (h : priced l (k+1) x (instanceRows k V G) +
        (k+1)*multiplicity (k+1) (edgeList k V G) ≤ (instanceRows k V G).card*(k+1)) :
    l = k+1 ∧ ∃ f, assignment (k+1) V f ∧ ∀ i < k+1, x i = choiceText f i := by sorry

theorem median_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, choiceBudget k V G l x := by sorry

theorem median_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    l = k+1 ∧ ∀ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) ≤ k+1 := by sorry

theorem distinct_rows (m : ℕ) (h : 3 ≤ m) (r s : Row)
    (same : ∀ i < m, rowText r i = rowText s i) : r = s := by sorry

theorem exact_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    ∃ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) = k+1 := by sorry

end InsertionRadiusChallenge
