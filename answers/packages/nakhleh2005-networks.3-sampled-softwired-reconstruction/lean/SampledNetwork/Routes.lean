module

public import SampledNetwork.Decode

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j : X} {τ : V → ℕ}
namespace Network


abbrev Solid (N : Network V X) := {x // ¬N.retic x}

abbrev Tube (N : Network V X) :=
  ReflTransGen fun u v => N.arc u v ∧ N.retic v

abbrev Trace (N : Network V X) (s : V → V) :=
  ReflTransGen fun u v => N.switchArcs s u v ∧ N.retic v

def Choice (N : Network V X) (s : V → V) (u v : N.Solid) : Prop :=
  ∃ z, N.Trace s u.val z ∧ N.switchArcs s z v.val

lemma traced (e : N.Trace s u v) : N.Down s u v :=
  ReflTransGen.mono (fun _ _ a => a.1) _ _ e

lemma traced_tube (e : N.Trace s u v) : N.Tube u v :=
  ReflTransGen.mono (fun _ _ a => ⟨a.1.1,a.2⟩) _ _ e

variable {a b c : N.Solid}

lemma Choice.skel (e : N.Choice s a b) : N.skeletonArc a.val b.val := by
  obtain ⟨z,f,g⟩ := e
  exact ⟨a.property,b.property,z,traced_tube f,g.1⟩

namespace binary

variable (h : N.binary)
include h

lemma trace_above (e : N.Trace s u v) (nx : ¬N.retic x) (a : N.Down s x v) :
    N.Down s x u := by
  induction e with
  | refl => exact a
  | tail _ g ih =>
    exact ih ((h.down_last g.1 a).resolve_left (fun eq => nx (eq.symm ▸ g.2)))

lemma predecessor (e : N.Choice s a b) (nx : ¬N.retic x) :
    N.Down s x b.val ↔ x = b.val ∨ N.Down s x a.val := by
  obtain ⟨z,f,g⟩ := e
  constructor
  · exact fun d => (h.down_last g d).imp id (h.trace_above f nx)
  rintro (rfl|d)
  · exact .refl
  exact (d.trans (traced f)).tail g

lemma unique_choice (e : N.Choice s a c) (f : N.Choice s b c) : a = b := by
  obtain ⟨z,g,az⟩ := e
  obtain ⟨w,d,bw⟩ := f
  obtain rfl := h.switched_unique az bw
  exact Subtype.ext (h.antisymm (down_above (h.trace_above d a.property (traced g)))
    (down_above (h.trace_above g b.property (traced d))))

lemma tracing (hs : N.legalSwitch s) (v : V) :
    ∃ a : N.Solid, N.Trace s a.val v := by
  induction v using (measure (fun w => (univ.filter (N.Above · w)).card)).wf.induction with
  | h v ih =>
    by_cases n : N.retic v
    · obtain ⟨a,e⟩ := ih _ (h.ancestry (hs _ n))
      exact ⟨a,e.tail ⟨⟨hs _ n,fun _ => rfl⟩,n⟩⟩
    exact ⟨⟨v,n⟩,.refl⟩

lemma some_choice (hs : N.legalSwitch s) (ne : b.val ≠ N.root) :
    ∃ a, N.Choice s a b := by
  rcases (h.down_root hs b.val).cases_tail with eq|⟨z,_,g⟩
  · exact (ne eq).elim
  obtain ⟨a,e⟩ := h.tracing hs z
  exact ⟨a,z,e,g⟩

lemma exits_unique (e : N.Exit x y) (d : N.Exit x z) : y = z :=
  h.antisymm (h.directed e d.tip d.path) (h.directed d e.tip e.path)

lemma route (P : N.Solid → N.Solid → Prop)
    (fn : ∀ {a b c}, P a c → P b c → a = b)
    (edge : ∀ {a b}, P a b → N.skeletonArc a.val b.val) :
    ∃ s, N.legalSwitch s ∧ ∀ a b, P a b → N.Choice s a b := by
  let needed (x : V) (a : N.Solid) :=
    ∃ b, P a b ∧ N.Exit x b.val ∧ N.Tube a.val x
  have eq (x : V) (a b : N.Solid) (u : needed x a) (v : needed x b) : a = b := by
    obtain ⟨c,e,f,_⟩ := u
    obtain ⟨d,r,g,_⟩ := v
    have same : c = d := Subtype.ext (h.exits_unique f g)
    exact fn e (same.symm ▸ r)
  obtain ⟨d,hd⟩ := N.choose_switch
  have pick (x : V) : ∃ y, N.retic x → N.arc y x ∧
      ∀ a, needed x a → N.Tube a.val y := by
    by_cases use : ∃ a, needed x a
    · obtain ⟨a,b⟩ := use
      rcases b.choose_spec.2.2.cases_tail with same|⟨z,e,g⟩
      · exact ⟨d x,fun n => (a.property (same ▸ n)).elim⟩
      exact ⟨z,fun _ => ⟨g.1,fun c f => eq x a c b f ▸ e⟩⟩
    exact ⟨d x,fun n => ⟨hd _ n,fun a f => (use ⟨a,f⟩).elim⟩⟩
  choose s hs using pick
  refine ⟨s,fun _ n => (hs _ n).1,?_⟩
  intro a b p
  obtain ⟨_,n,z,e,g⟩ := edge p
  have trace (x : V) (u : N.Tube a.val x) (v : N.retic x → N.Exit x b.val) :
      N.Trace s a.val x := by
    induction x using (measure (fun w => (univ.filter (N.Above · w)).card)).wf.induction with
    | h x ih =>
      rcases u.cases_tail with same|⟨y,_,f⟩
      · exact same.symm ▸ ReflTransGen.refl
      obtain ⟨ar,m⟩ := hs x f.2
      have r := ih (s x) (h.ancestry ar) (m _ ⟨b,p,v f.2,u⟩)
        (fun k => .next k ar (v f.2))
      exact r.tail ⟨⟨ar,fun _ => rfl⟩,f.2⟩
  exact ⟨z,trace z e (fun k => .next k g (.last n)),⟨g,fun r => (n r).elim⟩⟩

end binary

structure Match (N : Network V X) (M : Network W X) (f : N.Solid ≃ M.Solid) : Prop where
  roots : ∀ v, v.val = N.root ↔ (f v).val = M.root
  leaves : ∀ v i, v.val = N.leaf i ↔ (f v).val = M.leaf i
  follows : ∀ u v, N.skeletonArc u.val v.val ↔ M.skeletonArc (f u).val (f v).val

namespace Match

variable {f : N.Solid ≃ M.Solid}

lemma reverse (e : Match N M f) : Match M N f.symm where
  roots w := by simpa using (e.roots (f.symm w)).symm
  leaves w i := by simpa using (e.leaves (f.symm w) i).symm
  follows u v := by simpa using (e.follows (f.symm u) (f.symm v)).symm

lemma route (e : Match N M f) (h : N.binary) (g : M.binary) (s : V → V) :
    ∃ t, M.legalSwitch t ∧ ∀ a b, N.Choice s a b → M.Choice t (f a) (f b) := by
  let P (x y : M.Solid) := N.Choice s (f.symm x) (f.symm y)
  obtain ⟨t,ht,k⟩ := g.route P (fun a b => f.symm.injective (h.unique_choice a b))
    (fun c => (e.reverse.follows _ _).mpr (Choice.skel c))
  exact ⟨t,ht,fun a b r => k _ _ (by simpa [P] using r)⟩

lemma paths (e : Match N M f) (h : N.binary) (g : M.binary) (hs : N.legalSwitch s)
    {r' : W → W} (trace : ∀ a b, N.Choice s a b → M.Choice r' (f a) (f b))
    (a b : N.Solid) : N.Down s a.val b.val ↔ M.Down r' (f a).val (f b).val := by
  have eq (c : N.Solid) : a.val = c.val ↔ (f a).val = (f c).val :=
    ⟨fun q => congrArg Subtype.val (congrArg f (Subtype.ext q)),
      fun q => congrArg Subtype.val (f.injective (Subtype.ext q))⟩
  induction b using
      (measure (fun x : N.Solid => (univ.filter (N.Above · x.val)).card)).wf.induction with
  | h b ih =>
    by_cases root : b.val = N.root
    · have dest := (e.roots b).mp root
      constructor
      · intro d
        rcases d.cases_tail with q|⟨_,_,u⟩
        · exact (eq b).mp q.symm ▸ ReflTransGen.refl
        exact (h.no_parent _ (root ▸ u.1)).elim
      intro d
      rcases d.cases_tail with q|⟨_,_,u⟩
      · exact (eq b).mpr q.symm ▸ ReflTransGen.refl
      exact (g.no_parent _ (dest ▸ u.1)).elim
    obtain ⟨c,k⟩ := h.some_choice hs root
    have small : (univ.filter (N.Above · c.val)).card < (univ.filter (N.Above · b.val)).card := by
      apply card_lt_card
      refine ⟨fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans k.skel.path⟩,?_⟩
      intro sub
      exact k.skel.ne h (h.antisymm k.skel.path
        (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,.refl⟩))).2)
    rw [h.predecessor k a.property,g.predecessor (trace _ _ k) (f a).property]
    exact or_congr (eq b) (ih c small)

end Match
end Network

end

end SampledNetwork
