import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace SeparatorDefects
open scoped Classical

open scoped BigOperators Classical

variable {V W T C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def ReachInside (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ Relation.ReflTransGen
    (fun x y => x ∈ S ∧ y ∈ S ∧ G.Adj x y) a b

def Connected (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, ReachInside G S a b

noncomputable def boundary (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ A ∧ ∃ a ∈ A, G.Adj v a)

def Full (G : SimpleGraph V) (S A : Finset V) : Prop :=
  Connected G A ∧ Disjoint A S ∧ boundary G A = S

def Minimal (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A B, Full G S A ∧ Full G S B ∧ Disjoint A B

def Clique (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v

def Legal (color : V → C) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, color u = color v → u = v

def Proper (G : SimpleGraph V) (color : V → C) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → color u ≠ color v

def Crosses (G : SimpleGraph V) (S R : Finset V) : Prop :=
  ∃ u ∈ R, ∃ v ∈ R, u ∉ S ∧ v ∉ S ∧ ¬ ReachInside G (Finset.univ \ S) u v

structure TreeModel (H : SimpleGraph V) (W : Type) [Fintype W] [DecidableEq W] where
  host : SimpleGraph W
  isTree : host.IsTree
  support : V → Finset W
  connected : ∀ v, Connected host (support v)
  intersection : ∀ u v, u ≠ v →
    (H.Adj u v ↔ (support u ∩ support v).Nonempty)

noncomputable def fill (G H : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact H.edgeFinset \ G.edgeFinset

noncomputable def touched (G H : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => ∃ v, H.Adj u v ∧ ¬ G.Adj u v)

noncomputable def region {H : SimpleGraph V} (M : TreeModel H W) (A : Finset V) :
    Finset W := by
  classical
  exact A.biUnion M.support

noncomputable def bag {H : SimpleGraph V} (M : TreeModel H W) (a b : W) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v => a ∈ M.support v ∧ b ∈ M.support v)

noncomputable def hostEdges {H : SimpleGraph V} (M : TreeModel H W) : ℕ := by
  classical
  exact M.host.edgeFinset.card

noncomputable def dirtyBags {H : SimpleGraph V} (G : SimpleGraph V)
    (M : TreeModel H W) : ℕ := by
  classical
  exact (M.host.edgeFinset.filter (fun e => ∃ a b, e = s(a, b) ∧ ¬ Clique G (bag M a b))).card

noncomputable def overlapBound (G H : SimpleGraph V) : ℕ :=
  let x := (touched G H).card
  let f := (fill G H).card
  min (4 ^ x) (2 ^ x * (2 ^ f - 1))

noncomputable def separators (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (Minimal G)

noncomputable def noncliqueSeparators (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact (separators G).filter (fun S => ¬ Clique G S)

noncomputable def illegal (G : SimpleGraph V) (color : V → C) : Finset (Finset V) := by
  classical
  exact (separators G).filter (fun S => ¬ Legal color S)

noncomputable def «variables» (G : SimpleGraph V) (color : V → C) : Finset (Finset V) := by
  classical
  exact (separators G).filter (fun S => Legal color S ∧ ∃ R ∈ illegal G color, Crosses G S R)

noncomputable def actualIntersections [Fintype T] [DecidableEq T] (states : V → Finset T) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ (states u ∩ states v).Nonempty
  symm := by constructor; rintro u v ⟨h, hn⟩; exact ⟨h.symm, by simpa [Finset.inter_comm] using hn⟩
  loopless := by constructor; intro u h; exact h.1 rfl

def Hull [Fintype T] [DecidableEq T] (host : SimpleGraph W)
    (sample : T → W) (taxa : Finset T) (S : Finset W) : Prop :=
  Connected host S ∧ (∀ z ∈ taxa, sample z ∈ S) ∧
    ∀ Q, Connected host Q → (∀ z ∈ taxa, sample z ∈ Q) → S ⊆ Q

def SameUnordered {α : Type} (u v x y : α) : Prop :=
  (u = x ∧ v = y) ∨ (u = y ∧ v = x)

def CutClade [Fintype T] [DecidableEq T] (host : SimpleGraph W)
    (sample : T → W) (root : T) (D : Finset T) : Prop :=
  ∃ u v, host.Adj u v ∧
    ∀ z, z ∈ D ↔ ¬ Relation.ReflTransGen
      (fun a b => host.Adj a b ∧ ¬ SameUnordered u v a b) (sample root) (sample z)

def SameSignature [DecidableEq T] (cuts : List (Finset T)) (x y : T) : Prop :=
  ∀ cut ∈ cuts, x ∈ cut ↔ y ∈ cut

def FromGroups [DecidableEq T] (colors : V → C) (states : V → Finset T)
    (groups : C → List (Finset T)) : Prop :=
  Function.Injective (fun v => (colors v, states v)) ∧
  (∀ v, ∃ x, ∀ y, y ∈ states v ↔ SameSignature (groups (colors v)) x y) ∧
  (∀ c x, ∃ v, colors v = c ∧ ∀ y, y ∈ states v ↔ SameSignature (groups c) x y)

noncomputable def nestedCount [Fintype C] [DecidableEq T] (groups : C → List (Finset T)) :
    ℕ :=
  ∑ c, (List.product (groups c) (groups c)).countP (fun (a, b) => decide (a ⊂ b))

noncomputable def exceptional [Fintype T] [DecidableEq T] (host : SimpleGraph W)
    (sample : T → W) (root : T) (states : V → Finset T) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => root ∉ states v ∧ ¬ CutClade host sample root (states v))

noncomputable def rootDefects [DecidableEq T] (G H : SimpleGraph V)
    (root : T) (states : V → Finset T) : ℕ := by
  classical
  exact ((fill G H).filter (fun e => ∃ a b, e = s(a, b) ∧
    ((root ∈ states a ∧ root ∉ states b) ∨ (root ∉ states a ∧ root ∈ states b)))).card

abbrev Mask (T C : Type) := T → C → Bool

def maskWeight [Fintype T] [Fintype C] (p : ℝ) (mask : Mask T C) : ℝ :=
  ∏ t : T, ∏ c : C, if mask t c then 1 - p else p

noncomputable def probability [Fintype T] [Fintype C] (p : ℝ)
    (event : Mask T C → Prop) : ℝ := by
  classical
  exact ∑ mask : Mask T C, if event mask then maskWeight p mask else 0

def Lost (support : Finset T) (a b : C) (mask : Mask T C) : Prop :=
  ∀ t ∈ support, mask t a = false ∨ mask t b = false

noncomputable def lostCount {E : Type} [Fintype E] (support : E → Finset T)
    (colors : E → C × C) (mask : Mask T C) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun e => Lost (support e) (colors e).1 (colors e).2 mask)).card

inductive ThetaVertex (r : ℕ)
  | start | finish | a (i : Fin r) | b (i : Fin r)
  deriving DecidableEq, Fintype

def forward {r : ℕ} : ThetaVertex r → ThetaVertex r → Prop
  | .start, .a _ => True
  | .a i, .b j => i = j
  | .b _, .finish => True
  | _, _ => False

def theta (r : ℕ) : SimpleGraph (ThetaVertex r) where
  Adj u v := u ≠ v ∧ (forward u v ∨ forward v u)
  symm := by constructor; rintro u v ⟨h, hadj⟩; exact ⟨h.symm, hadj.symm⟩
  loopless := by constructor; intro u h; exact h.1 rfl

def thetaColor {r : ℕ} : ThetaVertex r → ℕ
  | .start => 0
  | .finish => 1
  | .a i => i.val + 2
  | .b i => (i.val + r - 1) % r + 2

end SeparatorDefects
-- END SHARED DEFINITIONS
