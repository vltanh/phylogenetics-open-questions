module

public import SampledNetwork.Defs

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X}
  {u v w x y z a b c p q : V} {S : Finset X} {s t : V → V}


lemma reach_iff {α : Type} {R : α → α → Prop} {x y : α} :
    reach R x y ↔ ReflTransGen R x y := by
  rw [reach, reflTransGen_iff_eq_or_transGen, eq_comm]

namespace Network

def pa (N : Network V X) (v : V) : Finset V := univ.filter (N.arc · v)
def ch (N : Network V X) (u : V) : Finset V := univ.filter (N.arc u)

abbrev Above (N : Network V X) := ReflTransGen N.arc
abbrev Down (N : Network V X) (s : V → V) := ReflTransGen (N.switchArcs s)
abbrev Line (N : Network V X) :=
  ReflTransGen (fun u v => N.arc u v ∧ N.indegree v = 1)

@[simp] lemma mem_pa : u ∈ N.pa v ↔ N.arc u v := by simp [pa]
@[simp] lemma mem_ch : v ∈ N.ch u ↔ N.arc u v := by simp [ch]
@[simp] lemma pa_card (N : Network V X) (v : V) : (N.pa v).card = N.indegree v := rfl
@[simp] lemma ch_card (N : Network V X) (v : V) : (N.ch v).card = N.outdegree v := rfl

lemma legal_edge (a : N.arc u v) (n : N.indegree v = 1) (s : V → V) :
    N.switchArcs s u v := by
  exact ⟨a, fun h => False.elim (by unfold retic at h; omega)⟩

lemma line_down (s : V → V) (r : N.Line u v) : N.Down s u v :=
  ReflTransGen.mono (fun _ _ a => legal_edge a.1 a.2 s) _ _ r

lemma down_above (r : N.Down s u v) : N.Above u v :=
  ReflTransGen.mono (fun _ _ a => a.1) _ _ r

lemma line_above (r : N.Line u v) : N.Above u v :=
  ReflTransGen.mono (fun _ _ a => a.1) _ _ r

lemma one_pa (n : N.indegree v = 1) (a : N.arc u v) (b : N.arc w v) : u = w :=
  card_le_one.mp (show (N.pa v).card ≤ 1 from n.le) _ (mem_pa.mpr a) _ (mem_pa.mpr b)

lemma one_ch (n : N.outdegree v = 1) (a : N.arc v u) (b : N.arc v w) : u = w :=
  card_le_one.mp (show (N.ch v).card ≤ 1 from n.le) _ (mem_ch.mpr a) _ (mem_ch.mpr b)

lemma positive_out (a : N.arc u v) : 0 < N.outdegree u :=
  card_pos.mpr (show (N.ch u).Nonempty from ⟨v, mem_ch.mpr a⟩)

lemma positive_in (a : N.arc u v) : 0 < N.indegree v :=
  card_pos.mpr (show (N.pa v).Nonempty from ⟨u, mem_pa.mpr a⟩)

lemma parents (h : N.retic v) : ∃ a b, a ≠ b ∧ ∀ w, N.arc w v ↔ w = a ∨ w = b := by
  obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp (show (N.pa v).card = 2 from h)
  exact ⟨a, b, ne, fun w => by simp [← mem_pa, eq]⟩

lemma choose_switch (N : Network V X) : ∃ s, N.legalSwitch s := by
  have h (v : V) : ∃ p, N.retic v → N.arc p v := by
    by_cases hh : N.retic v
    · obtain ⟨a, _, _, pa⟩ := parents hh
      exact ⟨a, fun _ => (pa _).mpr (.inl rfl)⟩
    exact ⟨N.root, fun h => (hh h).elim⟩
  exact Classical.axiomOfChoice h

lemma update_legal (hs : N.legalSwitch s) (a : N.arc u v) :
    N.legalSwitch (Function.update s v u) := by
  intro x h
  by_cases eq : x = v
  · simpa [eq] using a
  simpa [eq] using hs x h

lemma binaryTreeChild.core (h : N.binaryTreeChild) : N.binary :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,
    fun u _ => h.2.2.2.2.2.2.2 u⟩

namespace binary

lemma tree_arc (h : N.binary) (n : ¬ N.retic v) (a : 0 < N.outdegree v) :
    ∃ w, N.arc v w ∧ N.indegree w = 1 := h.2.2.2.2.2.2.2 _ n a


lemma rooted (h : N.binary) (v : V) : N.Above N.root v :=
  reach_iff.mp (h.2.1 _)

lemma no_parent (h : N.binary) (u : V) : ¬ N.arc u N.root :=
  fun a => (Nat.ne_of_gt (positive_in a)) h.2.2.1

lemma root_out (h : N.binary) : N.outdegree N.root = 2 := h.2.2.2.1

lemma leaf_iff (h : N.binary) (v : V) :
    N.outdegree v = 0 ↔ ∃ x, N.leaf x = v := h.2.2.2.2.1 _

lemma leaf_out (h : N.binary) (i : X) : N.outdegree (N.leaf i) = 0 :=
  (h.leaf_iff _).mpr ⟨i, rfl⟩

lemma leaf_in (h : N.binary) (i : X) : N.indegree (N.leaf i) = 1 :=
  h.2.2.2.2.2.1 _

lemma degrees (h : N.binary) (ne : v ≠ N.root) (n : 0 < N.outdegree v) :
    (N.indegree v = 1 ∧ N.outdegree v = 2) ∨ (N.indegree v = 2 ∧ N.outdegree v = 1) :=
  h.2.2.2.2.2.2.1 _ ne n

lemma child_cases (h : N.binary) (a : N.arc u v) :
    N.indegree v = 1 ∨ N.retic v := by
  by_cases hv : N.outdegree v = 0
  · obtain ⟨i, rfl⟩ := (h.leaf_iff _).mp hv
    exact .inl (h.leaf_in i)
  have ne : v ≠ N.root := fun eq => h.no_parent _ (eq ▸ a)
  exact (h.degrees ne (Nat.pos_of_ne_zero hv)).imp And.left And.left

lemma retic_out (h : N.binary) (hh : N.retic v) : N.outdegree v = 1 := by
  by_cases n : N.outdegree v = 0
  · obtain ⟨i, rfl⟩ := (h.leaf_iff _).mp n
    have := h.leaf_in i
    unfold retic at hh
    omega
  have ne : v ≠ N.root := by
    intro eq
    rw [retic, eq, h.2.2.1] at hh
    contradiction
  exact ((h.degrees ne (Nat.pos_of_ne_zero n)).resolve_left
    (fun x => by unfold retic at hh; have := x.1; omega)).2

lemma no_return (h : N.binary) (a : N.arc u v) (r : N.Above v u) : False :=
  h.1 _ (TransGen.trans_left (.single a) r)

lemma arc_ne (h : N.binary) (a : N.arc u v) : u ≠ v := by
  rintro rfl
  exact h.no_return a .refl

lemma antisymm (h : N.binary) (r : N.Above u v) (r' : N.Above v u) : u = v := by
  rcases r.cases_head with eq|⟨z, a, e⟩
  · exact eq
  exact (h.no_return a (e.trans r')).elim

lemma switched_unique (h : N.binary) (a : N.switchArcs s u v)
    (b : N.switchArcs s w v) : u = w := by
  rcases h.child_cases a.1 with n|n
  · exact one_pa n a.1 b.1
  exact (a.2 n).symm.trans (b.2 n)

lemma down_last (h : N.binary) (a : N.switchArcs s u v)
    (r : N.Down s w v) : w = v ∨ N.Down s w u := by
  rcases r.cases_tail with e|⟨z, l, b⟩
  · exact .inl e.symm
  rw [h.switched_unique b a] at l
  exact .inr l

lemma comparable (h : N.binary) (a : N.Down s x z) (b : N.Down s y z) :
    N.Down s x y ∨ N.Down s y x := by
  induction a with
  | refl => exact .inr b
  | tail r ar ih =>
    rcases h.down_last ar b with eq|p
    · exact .inl (eq.symm ▸ r.tail ar)
    exact ih p

lemma ancestry (h : N.binary) (a : N.arc u v) :
    (univ.filter (N.Above · u)).card < (univ.filter (N.Above · v)).card := by
  apply card_lt_card
  refine ⟨fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.tail a⟩, ?_⟩
  intro sub
  exact h.no_return a (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ v, .refl⟩))).2

lemma down_root (h : N.binary) (hs : N.legalSwitch s) (x : V) :
    N.Down s N.root x := by
  induction x using (measure (fun v => (univ.filter (N.Above · v)).card)).wf.induction with
  | h x ih =>
    rcases (h.rooted x).cases_tail with eq|⟨p, _, a⟩
    · exact eq.symm ▸ ReflTransGen.refl
    rcases h.child_cases a with n|n
    · exact (ih p (h.ancestry a)).tail (legal_edge a n s)
    exact (ih (s x) (h.ancestry (hs _ n))).tail ⟨hs _ n, fun _ => rfl⟩

end binary

namespace binaryTreeChild

lemma tree_child (h : N.binaryTreeChild) (n : 0 < N.outdegree v) :
    ∃ w, N.arc v w ∧ N.indegree w = 1 := h.2.2.2.2.2.2.2 _ n

lemma witness (h : N.binaryTreeChild) (v : V) : ∃ i, N.Line v (N.leaf i) := by
  let A := univ.filter (N.Line v)
  obtain ⟨x, hx, ma⟩ := A.exists_max_image (fun w => (univ.filter (N.Above · w)).card)
    (show A.Nonempty from ⟨v, mem_filter.mpr ⟨mem_univ _, .refl⟩⟩)
  have hv := (mem_filter.mp hx).2
  by_cases o : N.outdegree x = 0
  · obtain ⟨i, rfl⟩ := (h.core.leaf_iff _).mp o
    exact ⟨i, hv⟩
  obtain ⟨u, a, n⟩ := h.tree_child (Nat.pos_of_ne_zero o)
  exact (not_le.mpr (h.core.ancestry a) (ma u (mem_filter.mpr ⟨mem_univ _, hv.tail ⟨a,n⟩⟩))).elim

end binaryTreeChild
end Network

end

end SampledNetwork
