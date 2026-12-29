module

public import PairwiseBlob.Routes
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {V : Type} [DecidableEq V] {G : DAG V}

variable {a b c u v w x y z : V} {P Q : Finset V} {S T : V → Prop}

theorem Dominates.refl (G : DAG V) (S : V → Prop) (v : V) :
    Dominates G S v v := fun _ p => p.dst

theorem Dominates.trans (h₁ : Dominates G S u v) (h₂ : Dominates G S v w) :
    Dominates G S u w := by
  rintro _ ⟨x, hx, p⟩
  obtain ⟨_, _, pl, _, sub, _⟩ := p.split (h₂ ⟨x, hx, p⟩)
  exact sub (h₁ ⟨x, hx, pl⟩)

theorem Dominates.earlier (h₁ : Dominates G S u w) (h₂ : Dominates G S v w)
    (hw : Accessible G S w) (hle : G.rank u ≤ G.rank v) :
    Dominates G S u v := by
  obtain ⟨_, x, hx, p⟩ := hw
  obtain ⟨_, _, _, pr, _⟩ := p.split (h₂ ⟨x, hx, p⟩)
  intro Q q
  rcases mem_union.mp (h₁ (q.append pr)) with hu | hu
  · exact hu
  · have hev := (pr.ranks hu).1
    have he := (pr.ranks hu).2.2.1 (le_antisymm hev hle)
    exact he ▸ q.dst

/-- Common dominators of a reachable vertex are linearly ordered. -/
theorem choose_barrier [Fintype V] (hw : Accessible G S w) (ht : ∃ x, T x)
    (h : ∀ x, T x → ∃ d, Dominates G S d w ∧ Dominates G S d x) :
    ∃ d, Dominates G S d w ∧ ∀ y, T y → Dominates G S d y := by
  classical
  let U := Finset.univ.filter fun d =>
    Dominates G S d w ∧ ∃ x, T x ∧ Dominates G S d x
  obtain ⟨x, hx⟩ := ht
  obtain ⟨d, dw, dx⟩ := h x hx
  obtain ⟨u, hu, hm⟩ := exists_min_image U G.rank
    ⟨d, mem_filter.mpr ⟨mem_univ _, dw, x, hx, dx⟩⟩
  have huw := (mem_filter.mp hu).2.1
  refine ⟨u, huw, fun y hy => ?_⟩
  obtain ⟨v, vw, vy⟩ := h y hy
  have hv : v ∈ U := mem_filter.mpr ⟨mem_univ _, vw, y, hy, vy⟩
  exact (huw.earlier vw hw (hm v hv)).trans vy

theorem Meet.symm (h : Meet G S x y) : Meet G S y x :=
  fun _ _ p q hd => h q p hd.symm

theorem Meet.predecessor (h : Meet G S x y) (hne : x ≠ y)
    (hr : G.rank y ≤ G.rank x) (e : G.edge z x) : Meet G S z y := by
  intro P Q p q hd
  refine h (p.step e) q (disjoint_left.mpr ?_)
  intro v hv hvQ
  rcases mem_insert.mp hv with rfl | hv
  · obtain ⟨_, _, q⟩ := q
    exact (Nat.not_le_of_lt (q.before hvQ hne)) hr
  exact disjoint_left.mp hd hv hvQ

theorem meet_step [Fintype V] (hx : Accessible G S x) (hy : Accessible G S y)
    (hne : x ≠ y) (hr : G.rank y ≤ G.rank x) (h : Meet G S x y)
    (ih : ∀ z, G.edge z x → Accessible G S z → Meet G S z y →
      ∃ d, Dominates G S d z ∧ Dominates G S d y) :
    ∃ d, Dominates G S d x ∧ Dominates G S d y := by
  have hn : ¬S x := by
    intro hS
    obtain ⟨_, u, hu, q⟩ := hy
    refine h ⟨x, hS, .base _⟩ ⟨u, hu, q⟩ (disjoint_singleton_left.mpr ?_)
    exact fun hh => (Nat.not_le_of_lt (q.before hh hne)) hr
  let U := fun z => G.edge z x ∧ Accessible G S z
  have hu : ∃ z, U z := by
    obtain ⟨_, u, hu, p⟩ := hx
    cases p with
    | base => exact (hn hu).elim
    | step q e => exact ⟨_, e, _, u, hu, q⟩
  obtain ⟨d, hdy, hd⟩ := choose_barrier hy hu (fun z hz => by
    obtain ⟨u, hz', hy'⟩ := ih z hz.1 hz.2 (h.predecessor hne hr hz.1)
    exact ⟨u, hy', hz'⟩)
  refine ⟨d, ?_, hdy⟩
  rintro _ ⟨u, hu, p⟩
  cases p with
  | base => exact (hn hu).elim
  | step q e =>
    exact mem_insert_of_mem (hd _ ⟨e, _, u, hu, q⟩ ⟨u, hu, q⟩)

theorem meet_pair [Fintype V] (hx : Accessible G S x) (hy : Accessible G S y)
    (h : Meet G S x y) : ∃ d, Dominates G S d x ∧ Dominates G S d y := by
  induction n : G.rank x + G.rank y using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases he : x = y
    · subst y
      exact ⟨x, .refl G S x, .refl G S x⟩
    rcases le_total (G.rank y) (G.rank x) with hr | hr
    · apply meet_step hx hy he hr h
      intro z e hz hm
      exact ih _ (by have := G.rises e; omega) hz hy hm rfl
    obtain ⟨d, hdy, hdx⟩ := meet_step hy hx (Ne.symm he) hr h.symm (by
      intro z e hz hm
      exact ih _ (by have := G.rises e; omega) hz hx hm rfl)
    exact ⟨d, hdx, hdy⟩

/-- A common vertex blocks all routes when every pair of routes meets. -/
theorem barrier_of_meet [Fintype V] (ht : ∃ w, T w)
    (hr : ∀ w, T w → Accessible G S w)
    (hm : ∀ x y, T x → T y → Meet G S x y) : Barrier G S T := by
  obtain ⟨w, hw⟩ := ht
  obtain ⟨d, _, hd⟩ := choose_barrier (hr w hw) ⟨w, hw⟩ (fun x hx =>
    meet_pair (hr w hw) (hr x hx) (hm w x hw hx))
  exact ⟨d, hd⟩

end PairwiseBlob.Network
