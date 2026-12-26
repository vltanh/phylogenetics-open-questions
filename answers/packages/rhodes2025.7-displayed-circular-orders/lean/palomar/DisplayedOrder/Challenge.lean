import Mathlib

-- BEGIN GENERATED INDEPENDENT DEFINITIONS
namespace DisplayedOrder
inductive Tree (L V : Type)
  | leaf : L → Tree L V
  | node : V → Tree L V → Tree L V → Tree L V
  deriving DecidableEq

namespace Tree
variable {L K V : Type}
def leaves : Tree L V → List L
  | .leaf a => [a]
  | .node _ l r => leaves l ++ leaves r

def count : Tree L V → ℕ
  | .leaf _ => 1
  | .node _ l r => count l + count r

def word (b : V → Bool) : Tree L V → List L
  | .leaf a => [a]
  | .node v l r => if b v then word b r ++ word b l else word b l ++ word b r

def prune (f : L → Option K) : Tree L V → Option (Tree K V)
  | .leaf a => (f a).map Tree.leaf
  | .node v l r => match prune f l, prune f r with
    | none, none => none
    | some s, none => some s
    | none, some t => some t
    | some s, some t => some (.node v s t)

def optionWord (b : V → Bool) : Option (Tree L V) → List L
  | none => []
  | some t => word b t

def shape4 (k : Fin 5) (a b c d : L) (r s t : V) : Tree L V :=
  match k.val with
  | 0 => .node r (.node s (.node t (.leaf a) (.leaf b)) (.leaf c)) (.leaf d)
  | 1 => .node r (.node s (.leaf a) (.node t (.leaf b) (.leaf c))) (.leaf d)
  | 2 => .node r (.node s (.leaf a) (.leaf b)) (.node t (.leaf c) (.leaf d))
  | 3 => .node r (.leaf a) (.node s (.node t (.leaf b) (.leaf c)) (.leaf d))
  | _ => .node r (.leaf a) (.node s (.leaf b) (.node t (.leaf c) (.leaf d)))

def vertices : Tree L V → List V
  | .leaf _ => []
  | .node v l r => v :: (vertices l ++ vertices r)
end Tree
abbrev Q := Fin 3

abbrev Taxon4 := Fin 4

abbrev quartetIndex (i : ℕ) : Q := @Fin.ofNat 3 ⟨Nat.succ_ne_zero 2⟩ i

abbrev quartetTaxon (i : ℕ) : Taxon4 := @Fin.ofNat 4 ⟨Nat.succ_ne_zero 3⟩ i

def side (q : Q) (a : Taxon4) : Bool := match q.val with
  | 0 => decide (a.val < 2)
  | 1 => decide (a.val % 2 = 0)
  | _ => decide (a.val = 0 ∨ a.val = 3)

def pairTopology (a b : Taxon4) : Q :=
  if side (quartetIndex 0) a = side (quartetIndex 0) b then quartetIndex 0
  else if side (quartetIndex 1) a = side (quartetIndex 1) b then quartetIndex 1
  else quartetIndex 2

def crosses (q : Q) : List Taxon4 → Prop
  | [a,b,c,d] => side q a = side q c ∧ side q b = side q d ∧ side q a ≠ side q b
  | _ => False

instance (q : Q) (xs : List Taxon4) : Decidable (crosses q xs) := by
  unfold crosses
  split <;> infer_instance


def allowed (q : Q) (xs : List Taxon4) : Prop := ¬ crosses q xs

structure Frame (V : Type) where
  u : V
  v : V
  base : Q
  forbidden : Q

def base4 (k : Fin 5) (a b c d : Taxon4) : Q :=
  if k.val = 0 ∨ k.val = 2 then pairTopology a b
  else if k.val = 1 ∨ k.val = 3 then pairTopology b c
  else pairTopology c d

def frame4 {V : Type} : Tree Taxon4 V → Option (Frame V)
  | .node _ (.node s (.node t (.leaf a) (.leaf b)) (.leaf c)) (.leaf d) =>
      some ⟨s,t,pairTopology a b,pairTopology a c⟩
  | .node _ (.node s (.leaf a) (.node t (.leaf b) (.leaf c))) (.leaf d) =>
      some ⟨s,t,pairTopology b c,pairTopology a c⟩
  | .node _ (.node s (.leaf a) (.leaf b)) (.node t (.leaf c) (.leaf d)) =>
      some ⟨s,t,pairTopology a b,pairTopology a c⟩
  | .node _ (.leaf a) (.node s (.node t (.leaf b) (.leaf c)) (.leaf d)) =>
      some ⟨s,t,pairTopology b c,pairTopology a c⟩
  | .node _ (.leaf a) (.node s (.leaf b) (.node t (.leaf c) (.leaf d))) =>
      some ⟨s,t,pairTopology c d,pairTopology a c⟩
  | _ => none

def bits3 (r s t : Bool) (i : Fin 3) : Bool :=
  match i.val with
  | 0 => r
  | 1 => s
  | _ => t

structure Edge (V : Type) where
  u : V
  v : V
  parity : Bool
  deriving DecidableEq

def Meets {V : Type} (es : List (Edge V)) (b : V → Bool) : Prop :=
  ∀ e ∈ es, Bool.xor (b e.u) (b e.v) = e.parity

structure Check (L : Type) where
  select : L → Option Taxon4
  quartet : Q

def Check.valid {L V : Type} (t : Tree L V) (c : Check L) : Prop :=
  ∃ z, Tree.prune c.select t = some z ∧ Tree.count z = 4 ∧ (Tree.leaves z).Nodup

def reduced {L V : Type} (t : Tree L V) (c : Check L) : Tree Taxon4 V :=
  (Tree.prune c.select t).getD (.leaf (quartetTaxon 0))

def getFrame {L V : Type} (v0 : V) (t : Tree L V) (c : Check L) : Frame V :=
  (frame4 (reduced t c)).getD ⟨v0, v0, quartetIndex 0, quartetIndex 0⟩

def edgeFor {L V : Type} (v0 : V) (t : Tree L V) (c : Check L) : Option (Edge V) :=
  let f := getFrame v0 t c
  if c.quartet = f.base then none
  else some ⟨f.u,f.v,decide (c.quartet = f.forbidden)⟩

def generated {L V : Type} (v0 : V) (t : Tree L V) (cs : List (Check L)) : List (Edge V) :=
  cs.filterMap (edgeFor v0 t)

def Admissible {L V : Type} (t : Tree L V) (cs : List (Check L)) (b : V → Bool) : Prop :=
  ∀ c ∈ cs, allowed c.quartet ((Tree.word b t).filterMap c.select)

def optionMeets {V : Type} (oe : Option (Edge V)) (b : V → Bool) : Prop :=
  match oe with
  | none => True
  | some e => Bool.xor (b e.u) (b e.v) = e.parity

variable {V : Type}
inductive Connected (es : List (Edge V)) : V → V → Prop
  | refl (v : V) : Connected es v v
  | edge (e : Edge V) : e ∈ es → Connected es e.u e.v
  | symm {u v : V} : Connected es u v → Connected es v u
  | trans {u v w : V} : Connected es u v → Connected es v w → Connected es u w

def componentSetoid (es : List (Edge V)) : Setoid V where
  r := Connected es
  iseqv := ⟨Connected.refl,Connected.symm,Connected.trans⟩

abbrev Component (es : List (Edge V)) := Quotient (componentSetoid es)

def component (es : List (Edge V)) (v : V) : Component es := Quotient.mk _ v

abbrev Solution (es : List (Edge V)) := {b : V → Bool // Meets es b}

abbrev NormalSolution (es : List (Edge V)) (v0 : V) := {b : Solution es // b.val v0 = false}

noncomputable instance [Fintype V] (es : List (Edge V)) : Fintype (Component es) := Fintype.ofFinite _
noncomputable instance [Fintype V] (es : List (Edge V)) : Fintype (Solution es) := Fintype.ofFinite _
noncomputable instance [Fintype V] (es : List (Edge V)) (v0 : V) : Fintype (NormalSolution es v0) := Fintype.ofFinite _

inductive SignedWalk (es : List (Edge V)) : V → V → Bool → Prop
  | refl (u : V) : SignedWalk es u u false
  | edge (e : Edge V) : e ∈ es → SignedWalk es e.u e.v e.parity
  | symm {u v : V} {p : Bool} : SignedWalk es u v p → SignedWalk es v u p
  | trans {u v w : V} {p q : Bool} :
      SignedWalk es u v p → SignedWalk es v w q → SignedWalk es u w (Bool.xor p q)

def anchoredTree {L V : Type} (anchor : L) (v0 : V) (t : Tree L V) : Tree L V :=
  .node v0 (.leaf anchor) t

def anchoredWord {L V : Type} (anchor : L) (t : Tree L V) (b : V → Bool) : List L :=
  anchor :: Tree.word b t

def SameAnchoredCircle {L V : Type} (t : Tree L V) (f g : V → Bool) : Prop :=
  Tree.word f t = Tree.word g t ∨ Tree.word f t = (Tree.word g t).reverse

open scoped BigOperators
noncomputable def quartetDistance (q : Q) (pendant : Taxon4 → ℝ) (t : ℝ)
    (a b : Taxon4) : ℝ :=
  if a = b then 0 else pendant a + pendant b + if side q a = side q b then 0 else t

noncomputable def fourSum (d : Taxon4 → Taxon4 → ℝ) (j : Q) : ℝ :=
  if j.val = 0 then d (quartetTaxon 0) (quartetTaxon 1) + d (quartetTaxon 2) (quartetTaxon 3)
  else if j.val = 1 then d (quartetTaxon 0) (quartetTaxon 2) + d (quartetTaxon 1) (quartetTaxon 3)
  else d (quartetTaxon 0) (quartetTaxon 3) + d (quartetTaxon 1) (quartetTaxon 2)

noncomputable def pendantSum (p : Taxon4 → ℝ) : ℝ :=
  p (quartetTaxon 0) + p (quartetTaxon 1) + p (quartetTaxon 2) + p (quartetTaxon 3)

noncomputable def mass {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q) (j : Q) : ℝ :=
  ∑ i, if top i = j then w i * len i else 0

noncomputable def meanDistance {I : Type} [Fintype I] (w len : I → ℝ)
    (top : I → Q) (pendant : I → Taxon4 → ℝ) (a b : Taxon4) : ℝ :=
  ∑ i, w i * quartetDistance (top i) (pendant i) (len i) a b

noncomputable def commonSum {I : Type} [Fintype I] (w len : I → ℝ)
    (pendant : I → Taxon4 → ℝ) : ℝ :=
  ∑ i, w i * (pendantSum (pendant i) + ((2 : ℕ) : ℝ) * len i)

def MaximumIndex (s : Q → ℝ) (j : Q) : Prop := ∀ k, s k ≤ s j
end DisplayedOrder
-- END GENERATED INDEPENDENT DEFINITIONS

open DisplayedOrder DisplayedOrder.Tree
open scoped BigOperators
namespace DisplayedOrderChallenge
variable {L K V : Type}

theorem tree_prune_word (f : L → Option K) (b : V → Bool) (t : Tree L V) :
    (word b t).filterMap f = optionWord b (prune f t) := by
  sorry

theorem tree_complement_word (b : V → Bool) (t : Tree L V) :
    word (fun v => !(b v)) t = (word b t).reverse := by
  sorry

theorem tree_four_shape (z : Tree L V) (h : count z = 4) :
    ∃ (k : Fin 5) (a b c d : L) (r s t : V), z = shape4 k a b c d r s t := by
  sorry

theorem tree_word_eq_iff (t : Tree L V) (hn : (leaves t).Nodup) (f g : V → Bool) :
    word f t = word g t ↔ ∀ v ∈ vertices t, f v = g v := by
  sorry

theorem finite_rotation_table :
    ∀ (k : Fin 5) (a b c d : Taxon4) (r s t : Bool) (q : Q),
    [a,b,c,d].Nodup →
    (allowed q (Tree.word (bits3 r s t) (Tree.shape4 k a b c d 0 1 2)) ↔
      q = base4 k a b c d ∨ Bool.xor s t = decide (q = pairTopology a c)) := by
  sorry

theorem four_rotation {V : Type} (z : Tree Taxon4 V) (h : Tree.count z = 4)
    (hn : (Tree.leaves z).Nodup) (f : Frame V) (hf : frame4 z = some f)
    (b : V → Bool) (q : Q) :
    allowed q (Tree.word b z) ↔
      q = f.base ∨ Bool.xor (b f.u) (b f.v) = decide (q = f.forbidden) := by
  sorry

theorem rotation_reduction {L V : Type} (v0 : V) (t : Tree L V)
    (cs : List (Check L)) (hc : ∀ c ∈ cs, Check.valid t c) (b : V → Bool) :
    Admissible t cs b ↔ Meets (generated v0 t cs) b := by
  sorry

theorem anchored_rotation_reduction {L V : Type} (anchor : L) (v0 : V)
    (t : Tree L V) (cs : List (Check L))
    (hc : ∀ c ∈ cs, Check.valid (anchoredTree anchor v0 t) c) (b : V → Bool) :
    (∀ c ∈ cs, allowed c.quartet ((anchoredWord anchor t b).filterMap c.select)) ↔
      Meets (generated v0 (anchoredTree anchor v0 t) cs) b := by
  sorry

theorem same_circle_iff {L V : Type} (t : Tree L V)
    (hn : (Tree.leaves t).Nodup) (cover : ∀ v : V, v ∈ Tree.vertices t)
    (f g : V → Bool) :
    SameAnchoredCircle t f g ↔ f = g ∨ f = fun v => !(g v) := by
  sorry

theorem normalized_circle_injective {L V : Type} (t : Tree L V)
    (hn : (Tree.leaves t).Nodup) (cover : ∀ v : V, v ∈ Tree.vertices t)
    (es : List (Edge V)) (v0 : V) (f g : NormalSolution es v0)
    (h : SameAnchoredCircle t f.val.val g.val.val) : f = g := by
  sorry

theorem count_solutions [Fintype V] (es : List (Edge V)) (f : Solution es) :
    Fintype.card (Solution es) = 2 ^ Fintype.card (Component es) := by
  sorry

theorem count_normalized [Fintype V] (es : List (Edge V)) (v0 : V)
    (f : Solution es) :
    Fintype.card (NormalSolution es v0) = 2 ^ (Fintype.card (Component es) - 1) := by
  sorry

theorem odd_cycle_obstruction (es : List (Edge V)) (u : V)
    (h : SignedWalk es u u true) : ¬ Nonempty (Solution es) := by
  sorry

theorem quartet_four_sum (q j : Q) (p : Taxon4 → ℝ) (t : ℝ) :
    fourSum (quartetDistance q p t) j = pendantSum p + if q = j then 0 else 2*t := by
  sorry

theorem mean_four_sum {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q)
    (pendant : I → Taxon4 → ℝ) (j : Q) :
    fourSum (meanDistance w len top pendant) j =
      commonSum w len pendant - 2 * mass w len top j := by
  sorry

theorem mass_zero_iff {I : Type} [Fintype I] (w len : I → ℝ) (top : I → Q)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, 0 < len i) (j : Q) :
    mass w len top j = 0 ↔ ∀ i, top i ≠ j := by
  sorry

theorem maximum_iff_absent {I : Type} [Fintype I] (w len : I → ℝ)
    (top : I → Q) (pendant : I → Taxon4 → ℝ)
    (hw : ∀ i, 0 < w i) (hl : ∀ i, 0 < len i)
    (missing : Q) (hm : ∀ i, top i ≠ missing) (j : Q) :
    MaximumIndex (fourSum (meanDistance w len top pendant)) j ↔
      ∀ i, top i ≠ j := by
  sorry

theorem concentrated_violation {I : Type} [Fintype I] [DecidableEq I]
    (w g : I → ℝ) (i0 : I) (M r eta : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hg0 : g i0 ≤ -2) (hgood : ∀ i, i ≠ i0 → g i ≤ 2*M)
    (hM : 0 ≤ M) (hw0 : 1-r*eta ≤ w i0) :
    ∑ i, w i * g i ≤ -2 + 2*(M+1)*r*eta := by
  sorry

theorem explicit_violation (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r) :
    -2 + 2*(M+1)*r*(1/(4*r*(M+1))) = -(3/2 : ℝ) := by
  sorry

theorem bernoulli_survival (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (r : ℕ) :
    1-(r:ℝ)*eta ≤ (1-eta)^r := by
  sorry

theorem four_sum_error (d observed : Taxon4 → Taxon4 → ℝ) (eta : ℝ)
    (h : ∀ a b, |observed a b - d a b| ≤ eta) (j : Q) :
    |fourSum observed j - fourSum d j| ≤ 2*eta := by
  sorry

theorem robust_absence_test (s observed m : Q → ℝ) (K eta mu tau : ℝ)
    (heta : 0 ≤ eta) (hmu : 0 < mu)
    (hs : ∀ j, s j = K - 2*m j)
    (hm : ∀ j, m j = 0 ∨ mu ≤ m j)
    (hz : ∃ j, m j = 0)
    (herr : ∀ j, |observed j - s j| ≤ 2*eta)
    (htlo : 4*eta ≤ tau) (hthi : tau < 2*mu - 4*eta) (j : Q) :
    (∀ k, observed k - observed j ≤ tau) ↔ m j = 0 := by
  sorry

end DisplayedOrderChallenge
