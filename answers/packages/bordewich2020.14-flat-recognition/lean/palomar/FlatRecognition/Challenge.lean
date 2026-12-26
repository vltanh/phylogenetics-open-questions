module

public import Mathlib

@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace FlatRecognition

abbrev Matrix (ι α : Type) := ι → α → Bool

def proper {ι α : Type} (M : Matrix ι α) : Prop :=
  ∀ i, (∃ x, M i x = true) ∧ (∃ x, M i x = false)

def isOrder {α : Type} (w : List α) : Prop := w.Nodup ∧ ∀ x, x ∈ w

def orient {ι α : Type} (M : Matrix ι α) (s : ι → Bool) : Matrix ι α :=
  fun i x => xor (M i x) (s i)

def pairOK {α : Type} (w : List α) (u v : α → Bool) : Prop :=
  ¬ ∃ x y z, [x,y,z].Sublist w ∧ u x ≠ v x ∧ u y ≠ v y ∧ u z ≠ v z ∧
    u x = u z ∧ u x ≠ u y

def freeAt {ι α : Type} (M : Matrix ι α) (w : List α) : Prop :=
  ∀ i j, pairOK w (M i) (M j)

def unsignedFree {ι α : Type} (M : Matrix ι α) : Prop :=
  ∃ w, isOrder w ∧ freeAt M w

def allowedParity {ι α : Type} (M : Matrix ι α) (w : List α) (i j : ι)
    (b : Bool) : Prop := pairOK w (M i) (fun x => xor (M j x) b)

def forcedPair {ι α : Type} (M : Matrix ι α) (w : List α) (i j : ι) : Prop :=
  allowedParity M w i j false ≠ allowedParity M w i j true

noncomputable def componentCount {ι α : Type} (M : Matrix ι α) (w : List α) : ℕ :=
  Nat.card (Quot (forcedPair M w))

def cycleIncidence (k : ℕ) : Matrix (Fin k) (Fin k) :=
  fun i a => decide (a.val = i.val ∨ a.val = (i.val+1)%k)

def removeEdge {ι α : Type} (M : Matrix ι α) (e : ι) : Matrix {i : ι // i ≠ e} α :=
  fun i => M i.val

def transpose {ι α : Type} (M : Matrix ι α) : Matrix α ι := fun x i => M i x

def oppositeTaxa {ι α : Type} (M : Matrix ι α) : Matrix ι (Sum Bool α) :=
  fun i a => match a with
    | .inl b => b
    | .inr x => M i x

def adjacent {α : Type} (p q : List α) : Prop :=
  ∃ before after_ : List α, ∃ x y, x ≠ y ∧
    p = before ++ x::y::after_ ∧ q = before ++ y::x::after_

def successive {α : Type} : List (List α) → Prop
  | a::b::tail => adjacent a b ∧ successive (b::tail)
  | _ => True

def displays {α : Type} (w : List α) (row : α → Bool) : Prop :=
  ∃ l r : List α, w = l ++ r ∧ ∃ b : Bool,
    (∀ x ∈ l, row x = b) ∧ (∀ x ∈ r, row x = !b)

/-- Published simple allowable-sequence definition of flatness. -/
def Flat {ι α : Type} [Fintype α] (M : Matrix ι α) : Prop :=
  ∃ initial : List α, ∃ seq : List (List α), isOrder initial ∧
    seq.head? = some initial ∧ seq.getLast? = some initial.reverse ∧
    seq.length = (Fintype.card α).choose 2 + 1 ∧ successive seq ∧
    ∀ i, ∃ w ∈ seq, displays w (M i)

def onlyPairs {ι α : Type} [Fintype α] (M : Matrix ι α) : Prop :=
  ∀ i, (Finset.univ.filter (fun x => M i x = true)).card = 2

def separated {ι α : Type} (M : Matrix ι α) : Prop :=
  ∃ w, isOrder w ∧ ∀ i j, (¬ ∃ x, M i x = true ∧ M j x = true) →
    ∃ l r : List α, w = l ++ r ∧
      ((∀ x, M i x = true → x ∈ l) ∧ (∀ x, M j x = true → x ∈ r) ∨
       (∀ x, M j x = true → x ∈ l) ∧ (∀ x, M i x = true → x ∈ r))

def intervalLineGraph {ι α : Type} (M : Matrix ι α) : Prop :=
  ∃ low high : ι → ℝ, (∀ i, low i ≤ high i) ∧
    ∀ i j, (∃ x, M i x = true ∧ M j x = true) ↔ low i ≤ high j ∧ low j ≤ high i

def simpleRows {ι α : Type} (M : Matrix ι α) : Prop := Function.Injective M

abbrev Circuit (α : Type) := Finset α × Finset α

def scope {α : Type} [DecidableEq α] (c : Circuit α) : Finset α := c.1 ∪ c.2

def agrees {α : Type} (row : α → Bool) (c : Circuit α) : Prop :=
  (∀ x ∈ c.1, row x = true) ∧ (∀ x ∈ c.2, row x = false)

def candidate {ι α : Type} [DecidableEq α] (M : Matrix ι α)
    (q : Finset α) (c : Circuit α) : Prop :=
  scope c = q ∧ Disjoint c.1 c.2 ∧ c.1.Nonempty ∧ c.2.Nonempty ∧
    ∀ i, ¬agrees (M i) c ∧ ¬agrees (M i) c.swap

def elimination {α : Type} [DecidableEq α] (S : Finset (Circuit α)) : Prop :=
  ∀ c ∈ S, ∀ d ∈ S, c ≠ d.swap → ∀ x ∈ c.1 ∩ d.2,
    ∃ z ∈ S, z.1 ⊆ (c.1 ∪ d.1).erase x ∧ z.2 ⊆ (c.2 ∪ d.2).erase x

def circuitWitness {ι α : Type} [DecidableEq α] (M : Matrix ι α)
    (S : Finset (Circuit α)) : Prop :=
  (∀ c ∈ S, (scope c).card = 4 ∧ c.swap ∈ S ∧ candidate M (scope c) c) ∧
    (∀ q : Finset α, q.card = 4 → ∃ c ∈ S, scope c = q ∧
      ∀ d ∈ S, scope d = q → d = c ∨ d = c.swap) ∧ elimination S

noncomputable def fullSigns {ι α : Type} [Fintype α] [Fintype ι] [DecidableEq α]
    (M : Matrix ι α) : Finset (Finset α) := by
  classical
  let rows := Finset.univ.image (fun i : ι => Finset.univ.filter (fun x => M i x = true))
  exact insert ∅ (insert Finset.univ (rows ∪ rows.image (fun r => Finset.univ \ r)))

inductive addTopes {α : Type} [Fintype α] [DecidableEq α] :
    ℕ → Finset (Finset α) → Finset (Finset α) → Prop
  | nil (s) : addTopes 0 s s
  | step {k s t} (h : addTopes k s t) (a : Finset α) (ha : a ∈ t) (x : α) (b : Finset α)
      (near : b = if x ∈ a then a.erase x else insert x a) (fresh : b ∉ t) :
      addTopes (k+1) s (insert b (insert (Finset.univ \ b) t))

def fullTest {α : Type} [Fintype α] [DecidableEq α] (s : Finset (Finset α)) : Prop :=
  s.card = 2 * (Fintype.card α).choose 2 + 2 ∧ ∀ q : Finset α, q.card = 4 →
    (s.image (fun a => a ∩ q)).card = 14


abbrev Node (ι α : Type) := (ι × ι) ⊕ (α × α)

def opposite {ι α : Type} : Node ι α → Node ι α
  | .inl u => .inl u.swap
  | .inr v => .inr v.swap

def link {ι α : Type} (M : Matrix ι α) : Node ι α → Node ι α → Prop
  | .inl (i,j), .inr (x,y) =>
    M i x = true ∧ M j y = true ∧ M i y = false ∧ M j x = false
  | _, _ => False

def unobstructed {ι α : Type} (M : Matrix ι α) :=
  ∀ p, p ≠ opposite p → ¬ Relation.EqvGen (link M) p (opposite p)

def complementClosed {α : Type} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) :=
  ∀ a ∈ T, Finset.univ \ a ∈ T

def completeFamily {α : Type} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) :=
  fullTest T ∧ complementClosed T ∧ ∅ ∈ T

def uniformCircuits {α : Type} [DecidableEq α] (S : Finset (Circuit α)) :=
  (∀ c ∈ S, (scope c).card = 4 ∧ c.swap ∈ S ∧ Disjoint c.1 c.2 ∧
    c.1.Nonempty ∧ c.2.Nonempty) ∧
  (∀ q : Finset α, q.card = 4 → ∃ c ∈ S, scope c = q ∧
      ∀ d ∈ S, scope d = q → d = c ∨ d = c.swap) ∧ elimination S

def orthogonal {α : Type} (S : Finset (Circuit α)) (f : α → Bool) :=
  ∀ c ∈ S, ¬agrees f c ∧ ¬agrees f c.swap

def fullFaces {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset (Circuit α)) (T : Finset (Finset α)) :=
  ∀ f : α → Bool, Finset.univ.filter (fun x => f x = true) ∈ T ↔ orthogonal S f

def wallConnected {α : Type} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) :=
  ∀ U ⊂ T, U.Nonempty → ∃ a ∈ U, ∃ x : α, ∃ b ∈ T, b ∉ U ∧
    b = if x ∈ a then a.erase x else insert x a

def completionLaw (ι α : Type) [Fintype α] [Fintype ι] [DecidableEq α] :=
  ∀ N : Matrix ι α, proper N → 4 ≤ Fintype.card α →
    (Flat N ↔ ∃ T, completeFamily T ∧ fullSigns N ⊆ T)

def circuitLaw (α : Type) [Fintype α] [DecidableEq α] :=
  (∀ T : Finset (Finset α), completeFamily T → ∃ S, uniformCircuits S ∧ fullFaces S T) ∧
  (∀ S : Finset (Circuit α), uniformCircuits S → ∃ T, completeFamily T ∧ fullFaces S T)

def wallLaw (α : Type) [Fintype α] [DecidableEq α] :=
  ∀ T : Finset (Finset α), completeFamily T → wallConnected T

def Diff {α : Type} (u v : α → Bool) (x : α) := u x = true ∧ v x = false

def Front {α : Type} (w : List α) (u v : α → Bool) :=
  w.Pairwise fun x y => Diff v u x → Diff u v y → False

def Lined {ι α : Type} (M : Matrix ι α) (r : List ι) (w : List α) :=
  r.Pairwise fun i j => Front w (M i) (M j)

def SlashFree {ι α : Type} (M : Matrix ι α) := ∃ r w, isOrder r ∧ isOrder w ∧ Lined M r w

def atTaxon {ι α : Type} (M : Matrix ι α) (a : α) := orient M (fun i => M i a)

end FlatRecognition
-- END SHARED DEFINITIONS

namespace FlatRecognitionChallenge
open FlatRecognition

theorem simultaneous_flip {α : Type} (w : List α) (u v : α → Bool) :
    pairOK w (fun x => !(u x)) (fun x => !(v x)) ↔ pairOK w u v := by
  sorry

theorem parity_equivalence {ι α : Type} (M : Matrix ι α) (w : List α) (s : ι → Bool) :
    freeAt (orient M s) w ↔ ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  sorry

theorem orientation_count {ι α : Type} [Fintype ι] (M : Matrix ι α) (w : List α)
    (feasible : ∃ s, freeAt (orient M s) w) :
    Nat.card {s : ι → Bool // freeAt (orient M s) w} = 2^(componentCount M w) := by
  sorry

theorem geometric_bridge {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ s, unsignedFree (orient M s) := by
  sorry

theorem order_certificate {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (h : proper M) :
    Flat M ↔ ∃ w, isOrder w ∧ ∃ s : ι → Bool,
      ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  sorry

theorem dual_free {ι α : Type} [Fintype ι] [Fintype α] (M : Matrix ι α) :
    unsignedFree M ↔ unsignedFree (transpose M) := by
  sorry

theorem opposite_proper {ι α : Type} (M : Matrix ι α) : proper (oppositeTaxa M) := by
  sorry

theorem opposite_characterization {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) : Flat (oppositeTaxa M) ↔ unsignedFree M := by
  sorry

theorem graph_separation {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    unsignedFree M ↔ separated M := by
  sorry

theorem separation_interval {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    separated M ↔ intervalLineGraph M := by
  sorry

theorem anchored_graph {ι α : Type} [Fintype ι] [Fintype α]
    (M : Matrix ι α) (two : onlyPairs M) (simple : simpleRows M) :
    Flat (oppositeTaxa M) ↔ intervalLineGraph M := by
  sorry

theorem cycle_obstruction (k : ℕ) (large : 4 ≤ k) :
    ¬ Flat (oppositeTaxa (cycleIncidence k)) ∧
    ∀ e, Flat (oppositeTaxa (removeEdge (cycleIncidence k) e)) := by
  sorry

theorem radon_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α)
    (flatLaw : completionLaw ι α) (rankLaw : circuitLaw α) :
    Flat M ↔ ∃ S, circuitWitness M S := by
  sorry

theorem deficit_characterization {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (M : Matrix ι α) (h : proper M) (large : 4 ≤ Fintype.card α)
    (flatLaw : completionLaw ι α) (walls : wallLaw α) :
    let topes := fullSigns M
    let d := (Fintype.card α).choose 2 - (topes.card-2)/2
    Flat M ↔ ∃ S, addTopes d topes S ∧ fullTest S := by
  sorry

theorem slash_characterization {ι α : Type} [Fintype ι] (M : Matrix ι α) :
    unsignedFree M ↔ SlashFree M := by sorry

theorem normalize {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α] (M : Matrix ι α) :
    (∃ s, unsignedFree (orient M s)) ↔ ∃ a, SlashFree (atTaxon M a) := by sorry

theorem polynomial_reduction {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    (M : Matrix ι α) (h : proper M) : Flat M ↔ ∃ a, SlashFree (atTaxon M a) := by sorry

theorem slash_obstruction {ι α : Type} (M : Matrix ι α) (h : SlashFree M) : unobstructed M := by sorry

theorem linked_test {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]
    (M : Matrix ι α) (h : proper M)
    (hh : ∀ N : Matrix ι α, unobstructed N → SlashFree N) :
    Flat M ↔ ∃ a, unobstructed (atTaxon M a) := by sorry

theorem circuit_test {ι α : Type} [DecidableEq α] (M : Matrix ι α) (S : Finset (Circuit α)) :
    circuitWitness M S ↔ uniformCircuits S ∧ ∀ i, orthogonal S (M i) := by sorry

theorem extend_path {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {T U : Finset (Finset α)} (c : complementClosed T) (conn : wallConnected T)
    (seed : ∅ ∈ U) (sub : U ⊆ T) (cl : complementClosed U) :
    ∃ d, T.card = U.card + 2*d ∧ addTopes d U T := by sorry

end FlatRecognitionChallenge
