module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace TernaryTree
open Finset

abbrev Block := Finset ℕ
abbrev Family := Finset Block

def Lam (a b : Block) : Prop := a ⊆ b ∨ b ⊆ a ∨ a ∩ b = ∅

def Tree (f : Family) : Prop := ∀ a ∈ f, ∀ b ∈ f, Lam a b

def Touch (s a : Block) : Prop := ∃ i ∈ s, i ∈ a

def Straddles (s a b : Block) : Prop := Touch s a ∧ Touch s b

def Cross (s d : Block) : Prop :=
  Touch s d ∧ (∃ i ∈ s, i ∉ d) ∧ (∃ i ∈ d, i ∉ s)

def Gap (t f : Family) (s : Block) : Prop :=
  ∃ p ∈ t, ∃ q ∈ t, q ⊆ p ∧ s = p \ q ∧ (p ∈ f ∨ q ∈ f)

def Group (t f : Family) (s a b : Block) : Prop :=
  a ∈ t ∧ b ∈ t ∧ a ∩ b = ∅ ∧ s = a ∪ b ∧ (a ∈ f ∨ b ∈ f)

def Forced (t f : Family) (s : Block) : Prop :=
  ∃ a b, Group t f s a b ∧ ∃ w ∈ f, w ⊂ s ∧ Straddles w a b

def Reduced (t f bad : Family) : Prop :=
  ∀ s ∈ f, s ∈ bad ∨ s ∈ t ∨ Gap t f s ∨ Forced t f s

def Hits (f : Family) (d : Block) (m : Family) : Prop :=
  ∀ s ∈ f, ∀ x ∈ s, ∀ y ∈ s, x ∈ d → y ∉ d →
    ∃ w ∈ m, w ⊆ s ∧ (x ∈ w ∨ y ∈ w)

def mixed {P : Type} [DecidableEq P] (bag s : Finset P) : ℕ :=
  if (bag ∩ s).Nonempty ∧ (bag \ s).Nonempty then 1 else 0

def cost {P B : Type} [DecidableEq P] [Fintype B]
    (bags : B → Finset P) (s : Finset P) := ∑ v, mixed (bags v) s

structure Least {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (term colour side : Finset P) : Prop where
  agrees : side ∩ term = colour
  optimal : ∀ t, t ∩ term = colour → cost bags side ≤ cost bags t
  minimal : ∀ t, t ∩ term = colour → cost bags t ≤ cost bags side → side ⊆ t

def Child (f : Family) (v u : Block) : Prop :=
  v ∈ f ∧ v ⊂ u ∧ ∀ w ∈ f, v ⊂ w → w ⊂ u → False

def Incident (f : Family) (u : Block) (p : ℕ ⊕ Block) : Prop :=
  match p with
  | .inl x => u = {x}
  | .inr v => v = u ∨ Child f v u

def Inside (w : Block) (p : ℕ ⊕ Block) : Prop :=
  match p with
  | .inl x => x ∈ w
  | .inr v => v ⊂ w

def Below (w : Block) (p : ℕ ⊕ Block) : Prop :=
  match p with
  | .inl x => x ∈ w
  | .inr v => v ⊆ w

def Adj (f m : Family) (p q : ℕ ⊕ Block) : Prop :=
  ∃ v ∈ f, v ∉ m ∧ Incident f v p ∧ Incident f v q

def Plan (t f bad : Family) : Prop :=
  ∀ s ∈ f, s ∉ bad → s ∉ t → ¬ Gap t f s →
    ∃ replacements : Family,
      (∀ a ∈ replacements, ∃ b, Group t f s a b) ∧
      ¬Tree ((f.erase s) ∪ replacements)

def Displays (f : Family) (a b : Block) : Prop :=
  (a ∈ f ∧ b ∈ f) ∨ (a ∪ b ∈ f ∧ (a ∈ f ∨ b ∈ f))

def Options (t f : Family) (s : Block) (r : Family) : Prop :=
  ∀ a ∈ r, ∃ b, a ∩ b = ∅ ∧ s = a ∪ b ∧ Displays t a b ∧ Displays f a b

def Stable (t f bad : Family) : Prop :=
  ∀ s ∈ f, s ∈ bad ∨ s ∈ t ∨
    (∃ b, s ∩ b = ∅ ∧ Displays t s b ∧ (b ∈ f ∨ s ∪ b ∈ f)) ∨
    (∃ r, Options t f s r ∧ ¬ Tree ((f.erase s) ∪ r))

def Hamming {I A : Type} [Fintype I] [DecidableEq A] (x y : I → A) :=
  ∑ i, if x i = y i then 0 else (1 : ℕ)

end TernaryTree

namespace TernaryTreeChallenge
open TernaryTree Finset

theorem exclude (t f : Family) (s a b u : Block) (ht : TernaryTree.Tree t)
    (g : Group t f s a b) (ns : s ∉ t) (h : Straddles u a b)
    (small : u ⊂ s) : u ∉ t ∧ ¬Gap t f u := by
  sorry

theorem descend (t f : Family) (s a b u p q w : Block) (ht : TernaryTree.Tree t)
    (g : Group t f s a b) (h : Straddles u a b) (small : u ⊂ s)
    (pair : Group t f u p q) (child : Straddles w p q) : Straddles w a b := by
  sorry

theorem witness (t f bad : Family) (s a b : Block) (ht : TernaryTree.Tree t)
    (red : Reduced t f bad) (g : Group t f s a b) (ns : s ∉ t)
    (start : ∃ w ∈ f, w ⊂ s ∧ Straddles w a b) :
    ∃ w ∈ bad, w ∈ f ∧ w ⊂ s ∧ Straddles w a b := by
  sorry

theorem gap_shape (t f : Family) (s d : Block) (ht : TernaryTree.Tree t) (dt : d ∈ t)
    (g : Gap t f s) (cross : Cross s d) :
    ∃ p ∈ t, ∃ q ∈ t, q ⊆ d ∧ d ⊆ p ∧ q.Nonempty ∧
        s = p \ q ∧ (p ∈ f ∨ q ∈ f) := by
  sorry

theorem gap_hit (t f : Family) (s u d : Block) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (dt : d ∈ t) (sf : s ∈ f) (fu : u ∈ f) (gs : Gap t f s) (gu : Gap t f u)
    (cs : Cross s d) (cu : Cross u d) (low : u.card ≤ s.card)
    (x y : ℕ) (xs : x ∈ s) (ys : y ∈ s) (xd : x ∈ d) (yd : y ∉ d) :
    u ⊆ s ∧ (x ∈ u ∨ y ∈ u) := by
  sorry

theorem group_hit (t f bad : Family) (s d : Block) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (dt : d ∈ t) (red : Reduced t f bad) (force : Forced t f s) (cross : Cross s d)
    (x y : ℕ) (xs : x ∈ s) (ys : y ∈ s) (xd : x ∈ d) (yd : y ∉ d) :
    ∃ w ∈ bad, w ⊆ s ∧ (x ∈ w ∨ y ∈ w) := by
  sorry

theorem separator (t f bad : Family) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (red : Reduced t f bad) (d : Block) (dt : d ∈ t) :
    ∃ m : Family, m ⊆ f ∧ m.card ≤ 2 ∧ Hits f d (bad ∪ m) := by
  sorry

theorem palette (t f bad : Family) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (bf : bad ⊆ f) (red : Reduced t f bad) (d : Block) (changes : Family)
    (ct : changes ⊆ t) (separates : ∀ x ∈ d, ∀ y, y ∉ d →
      ∃ u ∈ changes, (x ∈ u ∧ y ∉ u) ∨ (y ∈ u ∧ x ∉ u)) :
    ∃ m : Family, m ⊆ f ∧ m.card ≤ bad.card + 2*changes.card ∧ Hits f d m := by
  sorry

theorem nested {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ⊆ d) : a ⊆ b := by
  sorry

theorem separate {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ∩ d = ∅) : a ∩ b = ∅ := by
  sorry

theorem least_exists {P B : Type} [DecidableEq P] [Fintype P] [Fintype B]
    (bags : B → Finset P) (t c : Finset P) (i : c ⊆ t) :
    ∃ s, Least bags t c s := by
  sorry

theorem switch (t f bad : Family) (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f)
    (stop : Plan t f bad) : Reduced t f bad := by
  sorry

theorem side (f : Family) (hf : TernaryTree.Tree f) (non : ∀ a ∈ f, a.Nonempty) (w v : Block) (wf : w ∈ f)
    (vf : v ∈ f) (ne : v ≠ w) (p : ℕ ⊕ Block) (on : Incident f v p) :
    Inside w p ↔ v ⊂ w := by
  sorry

theorem branch (f : Family) (hf : TernaryTree.Tree f) (non : ∀ a ∈ f, a.Nonempty) (w u v : Block) (child : Child f u w)
    (wf : w ∈ f) (vf : v ∈ f) (ne : v ≠ w)
    (p : ℕ ⊕ Block) (on : Incident f v p) :
    Below u p ↔ v ⊆ u := by
  sorry

theorem disconnect (f m : Family) (d root : Block) (hf : TernaryTree.Tree f)
    (non : ∀ a ∈ f, a.Nonempty) (r : root ∈ f) (sub : m ⊆ f)
    (hit : Hits f d m) (x y : ℕ) (xr : x ∈ root) (yr : y ∈ root)
    (sing : {x} ∈ f) (xd : x ∈ d) (yd : y ∉ d) :
    ¬ Relation.ReflTransGen (Adj f m) (.inl x) (.inl y) := by
  sorry

theorem price {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (f m : Family) (d root : Block) (hf : TernaryTree.Tree f) (non : ∀ a ∈ f, a.Nonempty)
    (r : root ∈ f) (sub : m ⊆ f) (hit : Hits f d m) (sing : ∀ x ∈ root, {x} ∈ f)
    (bags : B → Finset P) (node : B → Block) (inj : Function.Injective node)
    (allNodes : ∀ b, node b ∈ f) (tag : P → ℕ ⊕ Block)
    (inc : ∀ b, ∀ p ∈ bags b, Incident f (node b) (tag p))
    (t c s : Finset P) (a : Least bags t c s)
    (term : ∀ p ∈ t, ∃ x ∈ root, tag p = .inl x ∧ (x ∈ d ↔ p ∈ c)) :
    cost bags s ≤ m.card := by
  sorry

theorem channel {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (t f bad changes : Family) (d root : Block)
    (ht : TernaryTree.Tree t) (hf : TernaryTree.Tree f) (bf : bad ⊆ f) (red : Plan t f bad)
    (ct : changes ⊆ t) (separates : ∀ x ∈ d, ∀ y, y ∉ d →
      ∃ u ∈ changes, (x ∈ u ∧ y ∉ u) ∨ (y ∈ u ∧ x ∉ u))
    (non : ∀ a ∈ f, a.Nonempty) (r : root ∈ f) (sing : ∀ x ∈ root, {x} ∈ f)
    (bags : B → Finset P) (node : B → Block) (inj : Function.Injective node)
    (allNodes : ∀ b, node b ∈ f) (tag : P → ℕ ⊕ Block)
    (inc : ∀ b, ∀ p ∈ bags b, Incident f (node b) (tag p))
    (term colour : Finset P) (sub : colour ⊆ term)
    (coding : ∀ p ∈ term, ∃ x ∈ root, tag p = .inl x ∧ (x ∈ d ↔ p ∈ colour)) :
    ∃ side : Finset P, Least bags term colour side ∧
      cost bags side ≤ bad.card + 2*changes.card := by
  sorry

theorem obstruction_budget {I : Type} [DecidableEq I] (bad removed : Finset I)
    (n q : ℕ) (packs : Fin n → Finset I)
    (size : ∀ i, (packs i).card ≤ 3)
    (cover : removed = univ.biUnion packs)
    (dis : ∀ i j, i ≠ j → Disjoint (packs i) (packs j))
    (hit : ∀ i, ∃ x ∈ packs i, x ∈ bad) (cap : bad.card ≤ q) :
    removed.card ≤ 3*q := by
  sorry

theorem quadratic {I : Type} [Fintype I] (b q extra removed h c : ℕ)
    (dist count : I → ℕ) (del : removed ≤ 3*q) (scope : h ≤ 2*removed + q + extra)
    (total : ∑ i, dist i ≤ 2*h) (tube : ∀ i, count i ≤ 2*q + 2*h)
    (build : c ≤ b + ∑ i, dist i * count i) :
    c ≤ b + 2*(7*q+extra)*(2*q+2*(7*q+extra)) ∧
      (extra = 0 → c ≤ b + 224*q^2) := by
  sorry

theorem projection {I : Type} [Fintype I] (opt length : ℕ)
    (price : I → ℕ) (span : ∀ i, opt ≤ price i) (add : ∑ i, price i = length) :
    Fintype.card I * opt ≤ length := by
  sorry

theorem replication (b q t opt : ℕ) (lower : t*(b+q) ≤ opt) (upper : opt ≤ t*(b+q)) :
    opt = t*b + t*q := by
  sorry

theorem threshold (b q t opt answer slack : ℕ) (h : opt = t*b + t*q) (feas : opt ≤ answer)
    (small : slack < t) (yes : q = 0 → answer ≤ t*b + slack) :
    answer < t*b + t ↔ q = 0 := by
  sorry

theorem amplify (n c k : ℕ) (hn : 0 < n) (hk : 0 < k) (slack : ℕ)
    (bound : slack^k ≤ c * ((c+1)*n^(k-1))^(k-1)*n^(k-1)) :
    slack < (c+1)*n^(k-1) := by
  sorry

theorem choices (t f bad : Family) (g : Stable t f bad) : Plan t f bad := by
  sorry

theorem blocks {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → I × J → A) :
    ∑ e, Hamming (x e) (y e) =
      ∑ i, ∑ e, Hamming (fun j => x e (i,j)) (fun j => y e (i,j)) := by
  sorry

theorem amplify_lower {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → I × J → A) (opt : ℕ)
    (span : ∀ i, opt ≤ ∑ e, Hamming (fun j => x e (i,j)) (fun j => y e (i,j))) :
    Fintype.card I * opt ≤ ∑ e, Hamming (x e) (y e) := by
  sorry

theorem diagonal {I J A E : Type} [Fintype I] [Fintype J] [Fintype E] [DecidableEq A]
    (x y : E → J → A) :
    (∑ e, Hamming (fun z : I × J => x e z.2) (fun z => y e z.2)) =
      Fintype.card I * ∑ e, Hamming (x e) (y e) := by
  sorry

theorem decode {I A R : Type} [Fintype I] [DecidableEq A] [DecidableEq R]
    (g : (I → A) → R) (x y : I → A) :
    (if g x = g y then 0 else 1) ≤ Hamming x y := by
  sorry

theorem search_bound (b q r excess extra before after : ℕ) (hr : 1 ≤ r)
    (pen : excess ≤ q) (big : extra ≤ (r-1)*q)
    (bound : before ≤ b + 2*(7*excess+extra)*(2*excess+2*(7*excess+extra)))
    (drop : after ≤ before) :
    after ≤ b + 4*(r+6)*(r+7)*q^2 := by
  sorry

end TernaryTreeChallenge
