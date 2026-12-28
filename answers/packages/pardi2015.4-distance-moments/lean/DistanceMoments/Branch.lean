module

public import DistanceMoments.Cycle

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}
variable [Fintype E] [DecidableEq E] {L R : E → ℝ}
    {F G : Switch H → X × X → List E}

lemma Cactus.valid.retained_tree (n : N.valid) (u : N.treeEdge e) (s : Switch H) :
    N.retained s e :=
  fun j l => u j (l.symm ▸ (n.entrance _ _).1)

lemma Cactus.valid.retained_unique (n : N.valid) (m : N.incident e x) (k : N.incident f x)
    (v : ¬N.retained s e) (w : ¬N.retained s f) : e = f := by
  unfold Cactus.retained at v w
  push Not at v w
  obtain ⟨i,rfl⟩ := v
  obtain ⟨j,rfl⟩ := w
  have l := n.only ⟨_,(n.entrance _ _).1,m⟩ ⟨_,(n.entrance _ _).1,k⟩
  rw [l]

lemma Cactus.valid.retained_next (n : N.valid) (k : ¬N.tip x) (e : E) (s : Switch H) :
    ∃ f, N.incident f x ∧ N.retained s f ∧ f ≠ e := by
  have j := n.card_vertex k
  obtain ⟨f,m,r⟩ := exists_mem_ne (show 1 < (N.atVertex x).card by omega) e
  by_cases v : N.retained s f
  · exact ⟨f,atVertex_mem.mp m,v,r⟩
  have l : ¬ N.atVertex x ⊆ ({f,e} : Finset E) := by
    intro d
    have b := card_le_card d
    rw [card_pair r] at b;omega
  obtain ⟨g,t,u⟩ := not_subset.mp l
  simp only [mem_insert,mem_singleton,not_or] at u
  exact ⟨g,atVertex_mem.mp t,by_contra fun a =>
    u.1 (n.retained_unique (atVertex_mem.mp t) (atVertex_mem.mp m) a v),u.2⟩

lemma Cactus.valid.retained_cut (n : N.valid) (m : N.retained s e) :
    ∃ U, ∀ f, N.retained s f → (N.crosses U f ↔ f = e) := by
  by_cases v : N.treeEdge e
  · obtain ⟨U,k⟩ := n.cut_tree v
    exact ⟨U,fun _ _ => k _⟩
  unfold Cactus.treeEdge at v
  push Not at v
  obtain ⟨i,r⟩ := v
  obtain ⟨U,k⟩ := n.cut_pair r (n.entrance _ _).1 (m i)
  exact ⟨U,fun f b => (k f).trans (or_iff_left (b i))⟩

lemma Cactus.valid.extend_path (n : N.valid) (l : N.simplePath x y (e :: es))
    (p : ∀ g ∈ e :: es, N.retained s g) (g : N.joins f w x)
    (r : N.retained s f) (v : f ≠ e) : N.simplePath w y (f :: e :: es) := by
  obtain ⟨vs,k,t,m⟩ := l.unpack
  have z : f ∉ e :: es := by
    intro i
    have a := (List.mem_cons.mp i).resolve_left v
    cases vs with
    | nil => contradiction
    | cons u vs =>
      change N.joins e x u ∧ N.follows (u :: vs) es at m
      exact (List.nodup_cons.mp k).1 (m.2.visited a g.right)
  obtain ⟨U,j⟩ := n.retained_cut r
  have a : w ∉ x :: vs := by
    intro i
    have y' := m.visit (P := fun k => N.retained s k ∧ k ≠ f)
      (fun c b => ⟨p c b,fun d => z (d ▸ b)⟩) i
    exact (g.rev.cross.mp ((j _ r).mpr rfl))
      (y'.iff_of fun c _ _ u o => not_not.mp fun a => u.2 ((j _ u.1).mp (o.cross.mpr a)))
  exact ⟨w :: x :: vs,List.nodup_cons.mpr ⟨a,k⟩,rfl,t,g,m⟩

lemma Cactus.valid.outside_leaf (n : N.valid) (i : N.incident e x) (m : N.treeEdge e) :
    ∃ α es, N.simplePath (N.leaf α) x es ∧ e ∈ es := by
  classical
  let s : Switch H := fun _ => false
  let A (k : ℕ) := ∃ a es, N.simplePath a x es ∧ (∀ f ∈ es, N.retained s f) ∧
    e ∈ es ∧ es.length = k
  obtain ⟨a,b⟩ := i.join
  have v : A 1 :=
    ⟨a,[e],⟨[a,x],by simp [(n.ne b).symm],rfl,rfl,b.rev,trivial⟩,
      by simp [n.retained_tree m],by simp,rfl⟩
  have bound (k) (z : A k) : k ≤ Fintype.card E := by
    obtain ⟨_,es,p,_,_,rfl⟩ := z
    rw [← List.toFinset_card_of_nodup p.nodup]
    exact card_le_univ _
  obtain ⟨y,es,g,p,d,l⟩ := Nat.findGreatest_spec (bound _ v) v
  by_cases h : N.tip y
  · obtain ⟨α,rfl⟩ := h
    exact ⟨α,es,g,d⟩
  cases es with
  | nil => contradiction
  | cons f es =>
    obtain ⟨k,c,u,w⟩ := n.retained_next h f s
    obtain ⟨z,o⟩ := c.join
    have q : A (k :: f :: es).length := ⟨z,_,n.extend_path g p o.rev u w,
      by simpa only [List.forall_mem_cons] using And.intro u p,List.mem_cons_of_mem _ d,rfl⟩
    have t := Nat.le_findGreatest (bound _ q) q
    rw [List.length_cons,l] at t
    omega

end
end DistanceMoments
