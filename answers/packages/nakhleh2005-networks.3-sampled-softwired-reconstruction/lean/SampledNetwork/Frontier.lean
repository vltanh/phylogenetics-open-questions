module

public import SampledNetwork.Restrictions

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j k l d : X} {τ : V → ℕ}
open Network


def Network.Trip (N : Network V X) (s : V → V) (x y z : V) : Prop :=
  ∃ u, N.Down s u x ∧ N.Down s u y ∧ ¬N.Down s u z

lemma Network.Trip.swap (a : N.Trip s x y z) : N.Trip s y x z := by
  obtain ⟨u,hx,hy,hz⟩ := a
  exact ⟨u,hy,hx,hz⟩

lemma Network.Trip.exclude (a : N.Trip s x y z) (h : N.binaryTreeChild) :
    ¬ N.Trip s x z y := by
  obtain ⟨u,hx,hy,hz⟩ := a
  rintro ⟨v,vx,vz,vy⟩
  exact (h.core.comparable hx vx).elim (fun e => hz (e.trans vz)) (fun e => vy (e.trans hy))

lemma Network.Trip.separate (a : N.Trip s x y z) (h : N.binaryTreeChild)
    (hz : N.Down s u z) (nx : ¬ N.Down s u x) : ¬ N.Down s u y := by
  obtain ⟨v,vx,vy,vz⟩ := a
  intro uy
  exact (h.core.comparable uy vy).elim (fun e => nx (e.trans vx)) (fun e => vz (e.trans hz))

lemma Network.temporal.mono (ht : N.temporal τ) (a : N.Above u v) : τ u ≤ τ v := by
  induction a with
  | refl => exact le_rfl
  | tail _ b ih =>
    apply ih.trans
    have hh := ht _ _ b
    split at hh
    · exact hh.le
    exact hh.le

lemma Network.temporal.step (ht : N.temporal τ) (a : N.arc u v)
    (n : N.indegree v = 1) : τ u < τ v := by simpa [n] using ht _ _ a

lemma Network.temporal.flat (ht : N.temporal τ) (a : N.arc u v)
    (n : N.retic v) : τ u = τ v := by simpa [show N.indegree v = 2 from n] using ht _ _ a

lemma Network.binaryTreeChild.fork (h : N.binaryTreeChild) (n : N.outdegree p = 2)
    (a : N.arc p v) : ∃ w, v ≠ w ∧ N.arc p w ∧ ∀ z, N.arc p z → z = v ∨ z = w := by
  obtain ⟨r,t,ne,e⟩ := card_eq_two.mp (show (N.ch p).card = 2 from n)
  have spec (z : V) : N.arc p z ↔ z = r ∨ z = t := by simp [← mem_ch,e]
  have _ := h.core.arc_ne a
  rcases (spec v).mp a with rfl|rfl
  · exact ⟨t, ne, (spec _).mpr (.inr rfl), fun z => (spec z).mp⟩
  exact ⟨r, ne.symm, (spec _).mpr (.inl rfl), fun z b => ((spec z).mp b).symm⟩

lemma Network.binaryTreeChild.side (h : N.binaryTreeChild) (n : N.retic v)
    (a : N.arc p v) : N.outdegree p = 2 ∧ (p = N.root ∨ N.indegree p = 1) := by
  obtain ⟨w,b,o⟩ := h.tree_child (positive_out a)
  have ne : v ≠ w := by rintro rfl; exact absurd (show N.indegree v = 2 from n) (by omega)
  by_cases r : p = N.root
  · exact ⟨r.symm ▸ h.core.root_out, .inl r⟩
  obtain ⟨i,j⟩ := (h.core.degrees r (positive_out a)).resolve_right fun z => ne (one_ch z.2 a b)
  exact ⟨j,.inr i⟩

lemma Network.temporal.separate (ht : N.temporal τ) (hn : N.binaryTreeChild)
    (a : N.arc p v) (b : N.arc q v) (n : N.retic v) (np : p ≠ q) :
    ¬ N.Above p q := by
  intro e
  rcases e.cases_tail with eq|⟨r,f,g⟩
  · exact np eq.symm
  rcases (hn.side n b).2 with eq|one
  · exact hn.core.no_parent _ (eq ▸ g)
  have := (ht.mono f).trans_lt (ht.step g one)
  rw [ht.flat a n,ht.flat b n] at this
  exact lt_irrefl _ this

/-- A frontier retains an upper subgraph whose terminals represent active labels. -/
structure Frontier (N : Network V X) (S : Finset X) where
  net : N.binaryTreeChild
  time : V → ℕ
  sync : N.temporal time
  U : Finset V
  tip : X → V
  closed : ∀ {u v}, N.arc u v → v ∈ U → u ∈ U
  here : ∀ {i}, i ∈ S → tip i ∈ U
  forced : ∀ {i}, i ∈ S → N.Line (tip i) (N.leaf i)
  simple : ∀ {i}, i ∈ S → tip i = N.root ∨ N.indegree (tip i) = 1
  inj : ∀ {i j}, i ∈ S → j ∈ S → tip i = tip j → i = j
  terminal : ∀ {i v}, i ∈ S → v ∈ U → ¬ N.arc (tip i) v
  full : ∀ {u}, u ∈ U → (∀ i ∈ S, tip i ≠ u) → 0 < N.outdegree u ∧
    ∀ v, N.arc u v → v ∈ U

namespace Frontier

variable (F : Frontier N S)

def whole [Fintype X] (h : N.binaryTreeChild) (ht : N.temporal τ) :
    Frontier N (univ : Finset X) where
  net := h
  time := τ
  sync := ht
  U := univ
  tip := N.leaf
  closed _ _ := mem_univ _
  here _ := mem_univ _
  forced _ := .refl
  simple _ := .inr (h.core.leaf_in _)
  inj _ _ e := N.leaf.injective e
  terminal hi _ a := (Nat.ne_of_gt (positive_out a)) (h.core.leaf_out _)
  full := by
    intro u _ n
    refine ⟨Nat.pos_of_ne_zero ?_,fun _ _ => mem_univ _⟩
    intro e
    obtain ⟨i,hi⟩ := (h.core.leaf_iff _).mp e
    exact n i (mem_univ _) hi

def internal (u : V) := u ∈ F.U ∧ ∀ i ∈ S, F.tip i ≠ u
def T (s : V → V) (i j k : X) := N.Trip s (F.tip i) (F.tip j) (F.tip k)
def Pair (s : V → V) (i j : X) :=
  ∀ k ∈ S, i ≠ k → j ≠ k → F.T s i j k

lemma up (e : N.Above u v) (hv : v ∈ F.U) : u ∈ F.U := by
  induction e with
  | refl => exact hv
  | tail _ a ih => exact ih (F.closed a hv)

lemma above_tip (hi : i ∈ S) (hv : v ∈ F.U) (e : N.Above (F.tip i) v) :
    F.tip i = v := by
  rcases e.cases_head with eq|⟨w,a,r⟩
  · exact eq
  exact (F.terminal hi (F.up r hv) a).elim

lemma unique (hi : i ∈ S) (hj : j ∈ S) (e : N.Above (F.tip i) (F.tip j)) :
    i = j := F.inj hi hj (F.above_tip hi (F.here hj) e)

lemma under (a : N.arc u v) (hv : v ∈ F.U) : F.internal u :=
  ⟨F.closed a hv, fun _ hi eq => F.terminal hi hv (eq.symm ▸ a)⟩

lemma not_tip (hu : u ∈ F.U) (r : N.retic u) : F.internal u := by
  refine ⟨hu,?_⟩
  rintro i hi rfl
  rcases F.simple hi with eq|one
  · rw [retic,eq,F.net.2.2.1] at r
    contradiction
  unfold retic at r
  omega

lemma point (hu : u ∈ F.U) (no : ¬ F.internal u) : ∃ i ∈ S, F.tip i = u := by
  by_contra! neg
  exact no ⟨hu,neg⟩

lemma end_of_line (h : u ∈ F.U) : ∃ i ∈ S, N.Line u (F.tip i) := by
  let R := F.U.filter (N.Line u)
  obtain ⟨v,hv,mx⟩ := R.exists_max_image (fun w => (univ.filter (N.Above · w)).card)
    (show R.Nonempty from ⟨u, mem_filter.mpr ⟨h, .refl⟩⟩)
  obtain ⟨hv,e⟩ := mem_filter.mp hv
  by_cases vv : F.internal v
  · obtain ⟨pp,cc⟩ := F.full vv.1 vv.2
    obtain ⟨w,a,o⟩ := F.net.tree_child pp
    exact (not_le.mpr (F.net.core.ancestry a) (mx w
      (mem_filter.mpr ⟨cc _ a,e.tail ⟨a,o⟩⟩))).elim
  obtain ⟨i,hi,rfl⟩ := F.point hv vv
  exact ⟨i,hi,e⟩

lemma common (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (a : N.Down s u (N.leaf i)) (b : N.Down s u (N.leaf j)) :
    N.Down s u (F.tip i) := by
  rcases F.net.core.comparable a (line_down s (F.forced hi)) with r|r
  · exact r
  rcases F.net.core.comparable (r.trans b) (line_down s (F.forced hj)) with e|e
  · exact (ne (F.unique hi hj (down_above e))).elim
  exact (ne (F.unique hj hi (down_above e)).symm).elim

lemma original (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ne : i ≠ j) (nk : i ≠ k) :
    F.T s i j k ↔ N.Trip s (N.leaf i) (N.leaf j) (N.leaf k) := by
  constructor
  · rintro ⟨u,a,b,c⟩
    have e := a.trans (line_down s (F.forced hi))
    exact ⟨u,e,b.trans (line_down s (F.forced hj)), fun f =>
      c (F.common hk hi nk.symm f e)⟩
  rintro ⟨u,a,b,c⟩
  exact ⟨u,F.common hi hj ne a b,F.common hj hi ne.symm b a,
    fun e => c (e.trans (line_down s (F.forced hk)))⟩

lemma root_not_tip (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) : F.tip i ≠ N.root :=
  fun eq => ne (F.unique hi hj (eq.symm ▸ F.net.core.rooted _))

lemma pin (hi : i ∈ S) (a : N.arc u (F.tip i)) (s : V → V) :
    N.switchArcs s u (F.tip i) := by
  rcases F.simple hi with eq|one
  · exact (F.net.core.no_parent _ (eq ▸ a)).elim
  exact legal_edge a one s

lemma pinned (hi : i ∈ S) (a : N.arc u (F.tip i))
    (b : N.arc v (F.tip i)) : u = v :=
  F.net.core.switched_unique (F.pin hi a id) (F.pin hi b id)

lemma parent (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) : ∃ p, N.arc p (F.tip i) := by
  rcases (F.net.core.rooted (F.tip i)).cases_tail with eq|⟨p,_,a⟩
  · exact (F.root_not_tip hi hj ne eq).elim
  exact ⟨p,a⟩

end Frontier

end

end SampledNetwork
