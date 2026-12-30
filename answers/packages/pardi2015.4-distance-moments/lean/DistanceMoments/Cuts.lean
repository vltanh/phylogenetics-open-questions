module

public import DistanceMoments.Paths

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}

def Cactus.crosses (N : Cactus X V E H) (U : V → Prop) (e : E) :=
  ¬(U (N.ends e).1 ↔ U (N.ends e).2)

def Cactus.cut (N : Cactus X V E H) (U : V → Prop) (P : E → Prop) :=
  ∀ e, N.crosses U e ↔ P e

lemma Cactus.joins.cross (m : N.joins e x y) : N.crosses U e ↔ ¬ (U x ↔ U y) := by
  rcases m with a|a <;> simp [crosses,a];tauto

lemma Cactus.joins.through (m : N.joins e x y) (k : N.cut U P) : ¬(U x ↔ U y) ↔ P e :=
  m.cross.symm.trans (k e)

lemma Cactus.joins.same (m : N.joins e x y) (k : N.cut U P) (v : ¬ P e) : U x ↔ U y :=
  not_not.mp (fun p => v ((m.through k).mp p))

lemma Cactus.reach.same (m : N.reach P x y) (k : N.cut U T) (v : ∀ e, P e → ¬T e) :
    U x ↔ U y :=
  m.iff_of (fun e _ _ b c => c.same k (v e b))

lemma Cactus.follows.single (m : N.follows (x :: vs) es)
    (l : (x :: vs).getLast? = some y) (n : es.Nodup) (p : ∀ f ∈ es, N.crosses U f ↔ f = e) :
    e ∈ es ↔ ¬(U x ↔ U y) := by
  induction es generalizing x vs with
  | nil =>
    cases vs with
    | nil => simp at l;subst y;simp
    | cons => contradiction
  | cons f es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      change N.joins f x v ∧ N.follows (v :: vs) es at m
      have ⟨neq,du⟩ := List.nodup_cons.mp n
      have r := ih m.2 l du (fun k h => p _ (List.mem_cons_of_mem _ h))
      have b := (m.1.cross (U := U)).symm.trans (p f (by simp))
      rw [List.mem_cons]
      by_cases eq : f = e
      · subst f;tauto
      have w := Ne.symm eq
      tauto

lemma Cactus.simplePath.single (m : N.simplePath x y es)
    (p : ∀ f ∈ es, N.crosses U f ↔ f = e) : e ∈ es ↔ ¬ (U x ↔ U y) := by
  obtain ⟨vs,_,l,h⟩ := m.unpack
  exact h.single l m.nodup p

lemma Cactus.simpleCycle.not_single (m : N.simpleCycle es) (k : e ∈ es)
    (p : ∀ f ∈ es, N.crosses U f ↔ f = e) : False := by
  obtain ⟨_,d,a,vs,_,l⟩ := m
  exact (l.single (y := a) (List.getLast?_concat (l := a :: vs) (a := a)) d p).mp k Iff.rfl

variable [Fintype E] [DecidableEq E]

lemma Cactus.valid.adjoin (n : N.valid) (u : N.simplePath x y es) (l : N.joins e x y)
    (k : e ∉ es) : N.simpleCycle (es ++ [e]) := by
  obtain ⟨vs,d,a,p⟩ := u.unpack
  have b : 2 ≤ es.length := by
    cases es with
    | nil => exact False.elim (n.ne l u.nil)
    | cons f fs =>
      cases fs with
      | nil =>
        obtain ⟨v,m,z⟩ := u.uncons
        have t := z.nil
        subst v
        exact False.elim (k (by simp [n.same l m]))
      | cons => simp
  exact ⟨by simp;omega,by simpa [List.concat_eq_append] using (List.nodup_concat es e).mpr ⟨k,u.nodup⟩,
    x,vs,d,p.append_edge a l.rev⟩

lemma Cactus.valid.sever (n : N.valid) (m : P e)
    (q : ∀ h, e ∈ N.cycle h → ∃ f ∈ N.cycle h, f ≠ e ∧ P f) :
    ∃ U : V → Prop, N.crosses U e ∧ ∀ f, N.crosses U f → P f := by
  let U := N.reach (fun k => ¬ P k) (N.ends e).1
  refine ⟨U,fun h => ?_,fun f v => ?_⟩
  · have g := h.mp (.refl _ _ _)
    obtain ⟨es,a,b⟩ := g.simple
    obtain ⟨i,z⟩ := n.full (n.adjoin a (both_join N e) (fun l => b _ l m))
    obtain ⟨f,u,c,d⟩ := q i (by simp [← z])
    rw [← z,List.mem_toFinset,List.mem_append,List.mem_singleton] at u
    exact b _ (u.resolve_right c) d
  by_contra g
  have p := (both_join N f).step (P := fun k => ¬P k) g
  exact v ⟨fun z => z.comp p,fun z => z.comp p.rev⟩

lemma Cactus.valid.cut_tree (n : N.valid) (m : N.treeEdge e) :
    ∃ U : V → Prop, N.cut U (fun f => f = e) := by
  obtain ⟨U,v,p⟩ := n.sever (P := fun f => f = e) rfl (fun j q => False.elim (m j q))
  exact ⟨U,fun f => ⟨p f,fun g => g.symm ▸ v⟩⟩

lemma Cactus.valid.cut_pair (n : N.valid) (m : e ∈ N.cycle h) (v : f ∈ N.cycle h) (b : e ≠ f) :
    ∃ U : V → Prop, N.cut U (fun k => k = e ∨ k = f) := by
  obtain ⟨U,u,p⟩ := n.sever (P := fun k => k = e ∨ k = f) (Or.inl rfl)
    (fun j d => ⟨f,(n.one m d) ▸ v,b.symm,Or.inr rfl⟩)
  have c : N.crosses U f := by
    by_contra z
    obtain ⟨es,i,_,g⟩ := n.circular h
    refine i.not_single (e := e) (U := U) (by simpa [← g] using m) (fun k _ => ⟨fun w => ?_,
      fun a => a.symm ▸ u⟩)
    exact (p _ w).resolve_right (fun r => z (r ▸ w))
  exact ⟨U,fun k => ⟨p k,fun w => w.elim (fun a => a.symm ▸ u) (fun a => a.symm ▸ c)⟩⟩

end
end DistanceMoments
