module

public import MasnHardness.Mapping

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}
variable [DecidableEq α] [DecidableEq β]
  {U H K : Set (GraftVertex V W α)} {x y : W}
  {z : GraftVertex V W α} {s i j : Form (α × β)} {q : Form β}
open GraftVertex

def Form.subst (q : Form β) : Form α → Form (α × β)
  | .leaf a => q.map (Prod.mk a)
  | .fork l r => .fork (Form.subst q l) (Form.subst q r)

lemma Form.subst_tags (q : Form β) (t : Form α) :
    (Form.subst q t).tags = t.tags ×ˢ q.tags := by
  induction t with
  | leaf a =>
    ext ⟨b,c⟩
    simp [Form.subst,Form.tags,Form.tags_map]
  | fork l r ih it =>
    rw [Form.subst,Form.tags,Form.tags,ih,it,Finset.union_product]

def extend (N : Network V α) (W : Type) (A : Set V) : Set (GraftVertex V W α) := { z |
  match z with
  | outer x => x ∈ A
  | .inner a _ => ∃ x ∈ A, N.label x = some a }

omit [DecidableEq α] [DecidableEq β] in
lemma here_extend (P : Network W β) (h : u ∈ A) : mount N P u ∈ extend N W A := by
  unfold mount
  cases e : N.label u
  · exact h
  · exact ⟨u,h,e⟩

omit [DecidableEq α] [DecidableEq W] in
lemma extend_mono (N : Network V α) (W : Type) (h : A ⊆ B) : extend N W A ⊆ extend N W B := by
  intro z hz
  cases z with
  | outer x => exact h hz
  | inner a x =>
    obtain ⟨u,m,e⟩ := hz
    exact ⟨u,h m,e⟩

omit [DecidableEq α] [DecidableEq W] in
lemma extend_apart (N : Network V α) (W : Type) (h : Disjoint A B) :
    Disjoint (extend N W A) (extend N W B) := by
  apply Set.disjoint_left.mpr
  intro z hy hz
  cases z with
  | outer x => exact Set.disjoint_left.mp h hy hz
  | inner a x =>
    obtain ⟨u,m,e⟩ := hy
    obtain ⟨v,n,f⟩ := hz
    obtain rfl := N.distinct_labels e f
    exact Set.disjoint_left.mp h m n

lemma Span.subst (h : Span N A u t) (g : realizes P q) :
    Span (graft N P) (extend N W A) (mount N P u) (Form.subst q t) := by
  induction h with
  | @tip A u a m e =>
    rw [Form.subst,mount_leaf P e]
    exact g.at_start.push (inner_inj V a).injOn (fun _ _ f => g_inner_arc (label_in e) f)
      (fun x b f => g_mark.mpr ⟨label_in e,x,rfl,f⟩) (fun _ _ _ => ⟨u,m,e⟩)
  | pass hu e _ ih => exact .pass (here_extend P hu) (g_mount_arc P e) ih
  | fork hu e f i j d _ _ ih it =>
    exact .fork (here_extend P hu) (g_mount_arc P e) (g_mount_arc P f)
      (extend_mono _ _ i) (extend_mono _ _ j) (extend_apart _ _ d) ih it

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

lemma graft_lower (M : Network X α) (R : Network Y β) :
    treeOpt N M * treeOpt P R ≤ treeOpt (graft N P) (graft M R) := by
  rcases Nat.eq_zero_or_pos (treeOpt N M) with e|e
  · simp [e]
  rcases Nat.eq_zero_or_pos (treeOpt P R) with f|f
  · simp [f]
  obtain ⟨t,n,m,h⟩ := opt_attained e
  obtain ⟨q,p,r,g⟩ := opt_attained f
  have target := opt_bound (n.at_start.subst p).anywhere (m.at_start.subst r).anywhere
  rwa [Form.subst_tags,card_product,h,g] at target

end
end MasnHardnessChallenge
