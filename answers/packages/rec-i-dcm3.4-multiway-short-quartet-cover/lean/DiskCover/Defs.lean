import Mathlib

open scoped BigOperators Classical

namespace DiskCover

structure RootedBags (n taxa : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  depth : Fin n → ℕ
  depth_lt : ∀ v, depth v < n
  parent_lower : ∀ v ≠ root, depth (parent v) < depth v
  bag : Fin n → Finset (Fin taxa)

def RootedBags.adjacent {n taxa : ℕ} (T : RootedBags n taxa) (u v : Fin n) : Prop :=
  (u ≠ T.root ∧ T.parent u = v) ∨ (v ≠ T.root ∧ T.parent v = u)

def RootedBags.below {n taxa : ℕ} (T : RootedBags n taxa) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => c ≠ T.root ∧ T.parent c = p) u v

def RootedBags.connectedOccurrences {n taxa : ℕ} (T : RootedBags n taxa) : Prop :=
  ∀ x : Fin taxa, ∀ u v : Fin n, x ∈ T.bag u → x ∈ T.bag v →
    Relation.ReflTransGen (fun a b => T.adjacent a b ∧ x ∈ T.bag a ∧ x ∈ T.bag b) u v

def RootedBags.coversTaxa {n taxa : ℕ} (T : RootedBags n taxa) : Prop :=
  ∀ x : Fin taxa, ∃ v, x ∈ T.bag v

noncomputable def RootedBags.children {n taxa : ℕ} (T : RootedBags n taxa)
    (v : Fin n) : List (Fin n) :=
  (Finset.univ.filter (fun u => u ≠ T.root ∧ T.parent u = v)).toList

def RootedBags.topAux {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) : ℕ → Fin n → Fin n
  | 0, v => v
  | fuel + 1, v =>
      if v = T.root ∨ v ∈ cuts then v else T.topAux cuts fuel (T.parent v)

def RootedBags.top {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) (v : Fin n) : Fin n :=
  T.topAux cuts n v

def RootedBags.tops {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.image (T.top cuts)

def RootedBags.disk {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) (r : Fin n) : Finset (Fin taxa) :=
  (Finset.univ.filter (fun v => T.top cuts v = r)).biUnion T.bag

def RootedBags.feasible {n taxa : ℕ} (T : RootedBags n taxa)
    (cap : ℕ) (cuts : Finset (Fin n)) : Prop :=
  T.root ∉ cuts ∧ ∀ r ∈ T.tops cuts, (T.disk cuts r).card ≤ cap

def RootedBags.boundary {n taxa : ℕ} (T : RootedBags n taxa)
    (v : Fin n) : Finset (Fin taxa) :=
  T.bag v ∩ T.bag (T.parent v)

def chooseCuts {α : Type*} [DecidableEq α] (cap base : ℕ) : List (ℕ × α) → Finset α
  | [] => ∅
  | [(a, x)] => if base + a ≤ cap then ∅ else {x}
  | [(a, x), (b, y)] =>
      if base + a + b ≤ cap then ∅
      else if b ≤ a then
        if base + b ≤ cap then {x} else {x, y}
      else
        if base + a ≤ cap then {y} else {x, y}
  | _ => ∅

noncomputable def RootedBags.openSize {n taxa : ℕ} (T : RootedBags n taxa)
    (cap : ℕ) : ℕ → Fin n → ℕ
  | 0, u => (T.bag u).card
  | fuel + 1, u =>
      let base := (T.bag u).card
      let increments := (T.children u).map
        (fun v => (T.openSize cap fuel v - (T.boundary v).card, v))
      let removed := chooseCuts cap base increments
      base + ((increments.filter (fun pair => pair.2 ∉ removed)).map Prod.fst).sum

noncomputable def RootedBags.greedyCuts {n taxa : ℕ} (T : RootedBags n taxa)
    (cap : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).biUnion (fun u =>
    let increments := (T.children u).map
      (fun v => (T.openSize cap n v - (T.boundary v).card, v))
    chooseCuts cap (T.bag u).card increments)

def bestLeaf {α : Type*} [LinearOrder α] (cost : α → ℝ) (A : Finset α) (x : α) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, cost x < cost y ∨ (cost x = cost y ∧ x ≤ y)

end DiskCover
