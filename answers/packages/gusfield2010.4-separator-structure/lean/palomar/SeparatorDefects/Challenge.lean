import Mathlib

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

namespace SeparatorDefectsChallenge
open scoped Classical

open SeparatorDefects
open scoped BigOperators Classical

variable {V W T C : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem separator_description (G H : SimpleGraph V) (included : G ≤ H)
    (M : TreeModel H W) (S A B : Finset V)
    (fullA : Full G S A) (fullB : Full G S B) (parts : Disjoint A B) :
    (Disjoint (region M A) (region M B) →
      ∃ a b, M.host.Adj a b ∧ S ⊆ bag M a b ∧
        S \ touched G H = bag M a b \ touched G H) ∧
    ((region M A ∩ region M B).Nonempty →
      (∀ w, w ∈ region M A ∩ region M B ↔
        ∃ a ∈ A, ∃ b ∈ B, s(a, b) ∈ fill G H ∧ w ∈ M.support a ∩ M.support b) ∧
      (∀ v, v ∉ touched G H →
        (v ∈ S ↔ (M.support v ∩ region M A ∩ region M B).Nonempty))) := by
  sorry

theorem separator_and_ilp_bounds (G H : SimpleGraph V) (included : G ≤ H)
    (M : TreeModel H W) (color : V → C) :
    let x := (touched G H).card
    let rho := overlapBound G H
    (separators G).card ≤ 2 ^ x * hostEdges M + rho ∧
    (noncliqueSeparators G).card ≤ 2 ^ x * dirtyBags G M + rho ∧
    (Proper H color → (illegal G color).card ≤ rho) ∧
    («variables» G color).card ≤ 2 ^ x * dirtyBags G M + rho ∧
    (Proper H color →
      (illegal G color).card + («variables» G color).card.choose 2 ≤
        rho + (2 ^ x * dirtyBags G M + rho).choose 2) := by
  sorry

theorem grouped_defects [Fintype T] [DecidableEq T] [Fintype C]
    (H : SimpleGraph V) (M : TreeModel H W) (sample : T → W) (root : T)
    (color : V → C) (groups : C → List (Finset T)) (states : V → Finset T)
    (groupsAreCuts : ∀ c cut, cut ∈ groups c → CutClade M.host sample root cut)
    (realized : FromGroups color states groups)
    (hulls : ∀ v, Hull M.host sample (states v) (M.support v)) :
    let G := actualIntersections states
    let t := (exceptional M.host sample root states).card
    let beta := rootDefects G H root states
    G ≤ H ∧ Proper H color ∧ t ≤ nestedCount groups ∧
    (∀ u v, s(u, v) ∈ fill G H →
      (u ∈ exceptional M.host sample root states ∧
        (v ∈ exceptional M.host sample root states ∨ root ∈ states v)) ∨
      (v ∈ exceptional M.host sample root states ∧
        (u ∈ exceptional M.host sample root states ∨ root ∈ states u))) ∧
    (touched G H).card ≤ t + beta ∧ (fill G H).card ≤ t.choose 2 + beta := by
  sorry

theorem additional_edge_losses (G G' H : SimpleGraph V)
    (masked : G' ≤ G) (included : G ≤ H) :
    let ell := (fill G' G).card
    (touched G' H).card ≤ (touched G H).card + 2 * ell ∧
    (fill G' H).card ≤ (fill G H).card + ell := by
  sorry

theorem loss_probabilities [Fintype T] [Fintype C] {E : Type} [Fintype E]
    (support : E → Finset T) (cells : E → C × C)
    (twoColors : ∀ e, (cells e).1 ≠ (cells e).2)
    (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    let q := 1 - (1 - p) ^ 2
    (∀ e, probability p (Lost (support e) (cells e).1 (cells e).2) = q ^ (support e).card) ∧
    (∑ mask : Mask T C, maskWeight p mask * (lostCount support cells mask : ℝ)) =
      (∑ e, q ^ (support e).card) ∧
    ∀ u : ℕ, probability p (fun mask => u < lostCount support cells mask) ≤
      (∑ e, q ^ (support e).card) / (u + 1 : ℕ) := by
  sorry

theorem exchangeable_pairs (M a : ℕ) (hM : 2 ≤ M) (ha : 0 < a) (divides : a ∣ M)
    (pairs : Finset (Fin M × Fin M)) (separate : ∀ xy ∈ pairs, xy.1 ≠ xy.2) :
    let within := fun σ : Equiv.Perm (Fin M) =>
      (pairs.filter (fun xy => (σ xy.1).val / a = (σ xy.2).val / a)).card
    ((∑ σ : Equiv.Perm (Fin M), (within σ : ℝ)) /
      Fintype.card (Equiv.Perm (Fin M))) =
      (pairs.card : ℝ) * ((a : ℝ) - 1) / ((M : ℝ) - 1) := by
  sorry

theorem rectangle_obstruction (G : SimpleGraph V) (color : V → C)
    (a a' b b' : V) (first : a ≠ a') (second : b ≠ b')
    (matchedA : color a = color a') (matchedB : color b = color b')
    (adjAB : G.Adj a b) (adjAB' : G.Adj a b')
    (adjA'B : G.Adj a' b) (adjA'B' : G.Adj a' b') :
    ∀ S : Finset V, Legal color S → a ∉ S → a' ∉ S →
      ReachInside G (Finset.univ \ S) a a' := by
  sorry

theorem cyclic_theta (r : ℕ) (hr : 2 ≤ r) :
    (illegal (theta r) thetaColor).card = 2 ^ r - 2 ∧
    («variables» (theta r) thetaColor).card = 2 * r + 1 ∧
    (∀ S ∈ illegal (theta r) thetaColor,
      Crosses (theta r) S {ThetaVertex.start, ThetaVertex.finish}) ∧
    (∀ S ∈ illegal (theta r) thetaColor, ∀ R ∈ illegal (theta r) thetaColor, S ≠ R →
      ∃ K ∈ «variables» (theta r) thetaColor,
        (Crosses (theta r) S K ∧ ¬ Crosses (theta r) R K) ∨
        (Crosses (theta r) R K ∧ ¬ Crosses (theta r) S K)) ∧
    (∃ H : SimpleGraph (ThetaVertex r), theta r ≤ H ∧ Proper H thetaColor ∧
      (fill (theta r) H).card = r + 1 ∧ Nonempty (TreeModel H (Fin (2 * r)))) ∧
    ∀ (p : ℕ) (H : SimpleGraph (ThetaVertex r)), theta r ≤ H →
      Nonempty (TreeModel H (Fin p)) → r + 1 ≤ (fill (theta r) H).card := by
  sorry

end SeparatorDefectsChallenge
