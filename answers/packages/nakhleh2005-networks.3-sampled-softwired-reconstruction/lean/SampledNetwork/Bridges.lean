module

public import SampledNetwork.Graph

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}


namespace Network

abbrev sameEdge (N : Network V X) (a b : V) :=
  (N.arc a b ∧ ¬N.bridge a b) ∨ (N.arc b a ∧ ¬N.bridge b a)

abbrev sameBlock (N : Network V X) := ReflTransGen N.sameEdge

@[simp] lemma block_mem : v ∈ N.block u ↔ N.sameBlock u v := by
  simp [block, sameBlock, reach_iff]

lemma block_self (N : Network V X) (u : V) : u ∈ N.block u := block_mem.mpr .refl

lemma same_symm (r : N.sameBlock u v) : N.sameBlock v u := by
  induction r with
  | refl => exact .refl
  | tail _ a ih => exact .head a.symm ih

lemma block_eq (hu : v ∈ N.block u) : N.block v = N.block u := by
  have r := block_mem.mp hu
  ext z
  exact block_mem.trans ((Iff.intro r.trans (same_symm r).trans).trans block_mem.symm)

lemma block_iff : N.block v = N.block u ↔ v ∈ N.block u := by
  refine ⟨fun h => ?_, block_eq⟩
  rw [← h]
  exact N.block_self _

lemma nonbridge (a : N.arc u v) (b : ¬N.bridge u v) : v ∈ N.block u :=
  block_mem.mpr (.single (.inl ⟨a, b⟩))

abbrev track (N : Network V X) (p q : V) :=
  ReflTransGen (fun x y => (N.arc x y ∨ N.arc y x) ∧
    (x, y) ≠ (p, q) ∧ (y, x) ≠ (p, q)) p

namespace bridge

lemma stop (b : N.bridge p q) : ¬ N.track p q q :=
  fun r => b.2 (reach_iff.mpr r)

lemma reverse (b : N.bridge p q) (h : N.binary) (a : N.arc u v) : (v,u) ≠ (p,q) := by
  intro eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact h.no_return b.1 (.single a)

lemma back (b : N.bridge p q) (h : N.binary) (a : N.arc u v)
    (d : N.track p q v) : N.track p q u := by
  by_cases eq : (u,v) = (p,q)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .refl
  exact d.tail ⟨.inr a, b.reverse h a, eq⟩

lemma back_path (b : N.bridge p q) (h : N.binary) (a : N.Above u v)
    (d : N.track p q v) : N.track p q u := by
  induction a with
  | refl => exact d
  | tail _ e ih => exact ih (b.back h e d)

lemma cross (b : N.bridge p q) (h : N.binary)
    {R : V → V → Prop} (sub : ∀ a b, R a b → N.arc a b)
    (r : ReflTransGen R u v) (yes : N.track p q u) (no : ¬ N.track p q v) :
    R p q ∧ ReflTransGen R u p ∧ ReflTransGen R q v := by
  induction r with
  | refl => exact (no yes).elim
  | @tail x y r a ih =>
    by_cases eq : (x,y) = (p,q)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨a, r, .refl⟩
    obtain ⟨e, left, right⟩ := ih (fun hx =>
      no (hx.tail ⟨.inl (sub _ _ a), eq, b.reverse h (sub _ _ a)⟩))
    exact ⟨e, left, right.tail a⟩

lemma root (b : N.bridge p q) (h : N.binary) : N.track p q N.root :=
  b.back_path h (h.rooted p) .refl

lemma desc (b : N.bridge p q) (h : N.binary) :
    N.Above q x ↔ ¬ N.track p q x := by
  refine ⟨fun r t => b.stop (b.back_path h r t), fun no => ?_⟩
  exact (b.cross h (fun _ _ a => a) (h.rooted x) (b.root h) no).2.2

lemma switched (b : N.bridge p q) (h : N.binary)
    (hs : N.legalSwitch s) (r : N.Above q x) : N.Down s q x :=
  (b.cross h (fun _ _ a => a.1) (h.down_root hs x) (b.root h) ((b.desc h).mp r)).2.2

lemma kept (b : N.bridge p q) (h : N.binary)
    (hs : N.legalSwitch s) : N.switchArcs s p q :=
  (b.cross h (fun _ _ a => a.1) (h.down_root hs q) (b.root h) b.stop).1

lemma step (b : N.bridge p q) (h : N.binary) (a : N.arc u v)
    (nb : ¬N.bridge u v) (d : N.track p q u) : N.track p q v := by
  refine d.tail ⟨.inl a, ?_, b.reverse h a⟩
  intro eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact nb b

lemma along (b : N.bridge p q) (h : N.binary) (r : N.sameBlock u v)
    (d : N.track p q u) : N.track p q v := by
  induction r with
  | refl => exact d
  | tail _ a ih =>
    rcases a with ⟨e, ne⟩|⟨e, _⟩
    · exact b.step h e ne ih
    exact b.back h e ih

lemma leaves (b : N.bridge p q) (h : N.binary) : q ∉ N.block p :=
  fun r => b.stop (b.along h (block_mem.mp r) .refl)

lemma unique (b : N.bridge p q) (h : N.binary) (a : N.arc u q) : u = p := by
  by_contra ne
  have yes : N.track p q u := by
    by_contra no
    exact h.no_return a ((b.desc h).mpr no)
  exact b.stop (yes.tail ⟨.inl a, fun eq => ne (Prod.mk.inj eq).1, b.reverse h a⟩)

lemma normal (b : N.bridge p q) (h : N.binary) : N.indegree q = 1 := by
  rcases h.child_cases b.1 with n|n
  · exact n
  obtain ⟨u, v, ne, pa⟩ := parents n
  exact (ne ((b.unique h ((pa _).mpr (.inl rfl))).trans
    (b.unique h ((pa _).mpr (.inr rfl))).symm)).elim

end bridge

namespace binary

lemma hybrid_block (h : N.binary) (hh : N.retic x) : 1 < (N.block x).card := by
  obtain ⟨u, _, _, pa⟩ := parents hh
  have a := (pa u).mpr (.inl rfl)
  have no : ¬ N.bridge u x := fun hb => by
    have := hb.normal h
    unfold retic at hh
    omega
  exact one_lt_card.mpr ⟨u, block_mem.mpr (same_symm (block_mem.mp (nonbridge a no))),
    x, N.block_self x, h.arc_ne a⟩

lemma leaf_bridge (h : N.binary) {i : X} (a : N.arc u (N.leaf i)) :
    N.bridge u (N.leaf i) := by
  refine ⟨a, ?_⟩
  intro r
  rcases (reach_iff.mp r).cases_tail with eq|⟨z, _, hz⟩
  · exact h.arc_ne a eq.symm
  rcases hz.1 with e|e
  · exact hz.2.1 (Prod.ext (one_pa (h.leaf_in _) e a) rfl)
  exact Nat.ne_of_gt (positive_out e) (h.leaf_out i)

lemma leaf_block (h : N.binary) (i : X) : N.block (N.leaf i) = {N.leaf i} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨N.block_self _, fun z hz => ?_⟩
  rcases (block_mem.mp hz).cases_head with e|⟨u, a, _⟩
  · exact e.symm
  rcases a with ⟨a, _⟩|⟨a, no⟩
  · exact (Nat.ne_of_gt (positive_out a) (h.leaf_out _)).elim
  exact (no (h.leaf_bridge a)).elim

lemma internal (h : N.binary) (r : N.Above u v) (r' : N.Above v w)
    (mem : w ∈ N.block u) : v ∈ N.block u := by
  induction r with
  | refl => exact N.block_self _
  | @tail x y p a ih =>
    have hx := ih (.head a r')
    by_cases b : N.bridge x y
    · have hw : w ∈ N.block x := (block_eq hx).symm ▸ mem
      exact (b.stop (b.back_path h r' (b.along h (block_mem.mp hw) .refl))).elim
    rw [← block_eq hx]
    exact nonbridge a b

lemma transfer (h : N.binary) (r : N.Down s u v) (hv : v ∈ N.block u)
    (agree : ∀ x ∈ N.block u, N.retic x → s x = t x) : N.Down t u v := by
  induction r with
  | refl => exact .refl
  | @tail x y p a ih =>
    have hx := h.internal (down_above p) (.single a.1) hv
    exact (ih hx).tail ⟨a.1, fun hh => (agree _ hv hh).symm.trans (a.2 hh)⟩

lemma entry (h : N.binary) (u : V) :
    ∃ z ∈ N.block u, ∀ s, N.legalSwitch s → ∀ v ∈ N.block u, N.Down s z v := by
  obtain ⟨z, hz, mi⟩ := (N.block u).exists_min_image (fun w => (univ.filter (N.Above · w)).card)
    ⟨u, N.block_self _⟩
  by_cases eq : z = N.root
  · exact ⟨z, hz, fun s hs v _ => eq.symm ▸ h.down_root hs v⟩
  obtain e|⟨p, _, a⟩ := (h.rooted z).cases_tail
  · exact (eq e).elim
  have b : N.bridge p z := by
    by_contra no
    have hp : p ∈ N.block u := block_mem.mpr
      ((block_mem.mp hz).trans (same_symm (block_mem.mp (nonbridge a no))))
    exact (not_lt.mpr (mi _ hp)) (h.ancestry a)
  refine ⟨z, hz, fun s hs v hv => b.switched h hs ?_⟩
  apply (b.desc h).mpr
  intro hv'
  exact b.stop (b.along h ((same_symm (block_mem.mp hv)).trans (block_mem.mp hz)) hv')

end binary
end Network

end

end SampledNetwork
