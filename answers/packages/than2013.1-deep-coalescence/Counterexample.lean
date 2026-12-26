import Std

/-! Rooted binary trees with ten named taxa.  The upper bounds quantify over all
species trees, using a potential checked on all subsets and all split sizes. -/
namespace DeepCoalescence

abbrev Taxon := Fin 10
abbrev Mask := BitVec 10

inductive Tree where
  | tip (i : Taxon)
  | fork (l r : Tree)
deriving DecidableEq, Repr

def singleton (i : Taxon) : Mask := (1 : Mask) <<< i.val

def Tree.cluster : Tree → Mask
  | .tip i => singleton i
  | .fork l r => l.cluster ||| r.cluster

def Tree.size : Tree → Nat
  | .tip _ => 1
  | .fork l r => l.size + r.size

theorem Tree.size_pos (t : Tree) : 0 < t.size := by
  induction t with
  | tip => simp [Tree.size]
  | fork _ _ _ _ => simp only [Tree.size]; omega

def card (s : Mask) : Nat :=
  ((List.range 10).filter (fun i => s.getLsbD i)).length

/-- At each vertex, counting tips agrees with counting distinct labels. -/
def Tree.valid : Tree → Bool
  | .tip _ => true
  | .fork l r => l.valid && r.valid && (l.size + r.size == card (l.cluster ||| r.cluster))

def Tree.intact (gene : Tree) (s : Mask) : Nat :=
  match gene with
  | .tip _ => 0
  | .fork l r => (if (gene.cluster &&& s) == gene.cluster then 1 else 0)
                  + l.intact s + r.intact s

def weight (gene : Tree) (s : Mask) := card s - 1 - gene.intact s

/-- The full root cluster and pendant edges have zero weight on valid trees. -/
def cost (gene : Tree) : Tree → Nat
  | .tip _ => 0
  | .fork l r => cost gene l + cost gene r + weight gene (l.cluster ||| r.cluster)

def Tree.cherries : Tree → Nat
  | .tip _ => 0
  | .fork (.tip _) (.tip _) => 1
  | .fork l r => l.cherries + r.cherries

def treeA : Tree := .fork (.tip 9) (.fork (.tip 8) (.fork (.tip 7) (.fork (.tip 6)
  (.fork (.fork (.tip 0) (.tip 1)) (.fork (.fork (.tip 2) (.tip 3)) (.fork (.tip 4) (.tip 5)))))))

def treeB : Tree := .fork (.fork (.tip 0) (.fork (.tip 1) (.fork (.tip 2) (.fork (.tip 3) (.tip 4)))))
  (.fork (.tip 5) (.fork (.tip 6) (.fork (.tip 7) (.fork (.tip 8) (.tip 9)))))

def cat (first : List Taxon) (a b : Taxon) : Tree :=
  first.foldr (fun i t => .fork (.tip i) t) (.fork (.tip a) (.tip b))

def witnessA := cat [4,2,0,1,3,5,6,7] 8 9
def witnessB := cat [9,4,0,1,2,3,5,6] 7 8

def budget (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => budget f n + f (n+1)

theorem certificate (g : Tree) (f : Nat → Nat)
    (hs : ∀ a : Fin 1024, weight g (BitVec.ofNat 10 a.val) ≤ f (card (BitVec.ofNat 10 a.val)))
    (hsp : ∀ a b : Fin 11, 0 < a.val → 0 < b.val → a.val + b.val ≤ 10 →
      budget f a.val + budget f b.val + f (a.val+b.val) ≤ budget f (a.val+b.val))
    (s : Tree) (hv : s.valid = true) (hn : s.size ≤ 10) :
    cost g s ≤ budget f s.size := by
  induction s with
  | tip i => simp [cost]
  | fork l r hl hr =>
    simp only [Tree.valid, Bool.and_eq_true, beq_iff_eq] at hv
    simp only [Tree.size] at hn ⊢
    obtain ⟨⟨vl,vr⟩, hc⟩ := hv
    have L := hl vl (by omega)
    have R := hr vr (by omega)
    let u := l.cluster ||| r.cluster
    have w := hs ⟨u.toNat, u.isLt⟩
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
    change l.size + r.size = card u at hc
    have split := hsp ⟨l.size, by omega⟩ ⟨r.size, by omega⟩ l.size_pos r.size_pos hn
    change budget f l.size + budget f r.size + f (l.size+r.size) ≤ budget f (l.size+r.size) at split
    change cost g l + cost g r + weight g u ≤ _
    rw [← hc] at w
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add L R) w) split

def envelopeA (k : Nat) := if k = 10 then 0 else min (k-1) 6
def envelopeB (k : Nat) := if k = 10 then 0 else if k = 9 then 4 else k-1

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem boundsA : ∀ a : Fin 1024, weight treeA (BitVec.ofNat 10 a.val)
    ≤ envelopeA (card (BitVec.ofNat 10 a.val)) := by decide +kernel
private theorem boundsB : ∀ a : Fin 1024, weight treeB (BitVec.ofNat 10 a.val)
    ≤ envelopeB (card (BitVec.ofNat 10 a.val)) := by decide +kernel

/-- An attained maximum, stated directly over arbitrary valid species trees. -/
def HasDiameter (g : Tree) (d : Nat) : Prop :=
  (∃ s : Tree, s.valid = true ∧ s.size = 10 ∧ cost g s = d) ∧
  ∀ s : Tree, s.valid = true → s.size = 10 → cost g s ≤ d

theorem diameterA : HasDiameter treeA 33 := by
  refine ⟨⟨witnessA, by decide, by decide, by decide⟩, ?_⟩
  intro s hv hn
  have h := certificate treeA envelopeA boundsA (by decide +kernel) s hv (by omega)
  rw [hn] at h
  exact h

theorem diameterB : HasDiameter treeB 32 := by
  refine ⟨⟨witnessB, by decide, by decide, by decide⟩, ?_⟩
  intro s hv hn
  have h := certificate treeB envelopeB boundsB (by decide +kernel) s hv (by omega)
  rw [hn] at h
  exact h

theorem cherry_counterexample :
    treeA.valid = true ∧ treeB.valid = true ∧ treeA.size = 10 ∧ treeB.size = 10 ∧
    treeA.cherries > treeB.cherries ∧ HasDiameter treeA 33 ∧ HasDiameter treeB 32 :=
  ⟨by decide, by decide, by decide, by decide, by decide, diameterA, diameterB⟩

end DeepCoalescence
