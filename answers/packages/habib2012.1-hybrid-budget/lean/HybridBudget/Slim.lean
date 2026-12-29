module

public import HybridBudget.Bypass

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}

lemma bypass_skips (ax : a ≠ x) (bx : b ≠ x)
    (e : Skip (Bypass E x) a b u v) : Path (Skip E a b) u v := by
  have aux {i j : V} (p : Bypass E x i j)
      (ne : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) : Path (Skip E a b) i j := by
    rcases p.2.2 with h|⟨t,h⟩
    · exact .single ⟨.inl h,ne⟩
    refine .head ⟨.inl t,?_⟩ (.single ⟨.inl h,?_⟩)
    · exact fun q => q.elim (fun d => bx d.2.symm) (fun d => ax d.2.symm)
    exact fun q => q.elim (fun d => ax d.1.symm) (fun d => bx d.1.symm)
  rcases e.1 with t|t
  · exact aux t e.2
  exact path_flip (fun _ _ p => skip_flip p) (aux t (skip_flip e).2)

lemma bypass_around (d : Drop E x) (ax : E a x) (xb : E x b)
    (e : Skip (Bypass E x) a b u v) : Side E u v ∧ u ≠ x ∧ v ≠ x := by
  have aux {i j : V} (t : Bypass E x i j)
      (ne : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) : E i j := by
    rcases t.2.2 with h|⟨p,q⟩
    · exact h
    exact (ne (.inl ⟨d.pin xb p ax,d.one q xb⟩)).elim
  rcases e.1 with t|t
  · exact ⟨.inl (aux t e.2),t.1,t.2.1⟩
  exact ⟨.inr (aux t (skip_flip e).2),t.2.1,t.1⟩

lemma ring_bypass_edge (d : Drop E x) (e : Bypass E x u v)
    (p : Path (Skip (Bypass E x) u v) u v) : Path (Ring E) u v := by
  rcases e.2.2 with uv|⟨ax,xb⟩
  · exact .single ⟨.inl uv,path_map (f:=id) (fun _ _ h => bypass_skips e.1 e.2.1 h) p⟩
  by_cases uv : u = v
  · rw [uv]
  have avoid (w : V) : Path (Skip E w x) u v := by
    apply path_sub _ p
    intro a b q
    obtain ⟨z,t,r⟩ := bypass_around d ax xb q
    exact ⟨z,fun ne => ne.elim (fun y => r y.2) (fun y => t y.1)⟩
  refine .head ⟨.inl ax, .tail (avoid u) ⟨.inr xb,?_⟩⟩
    (.single (ring_flip ⟨.inr xb,.tail (path_flip (fun _ _ t => skip_flip t) (avoid v))
      ⟨.inl ax,?_⟩⟩))
  · exact fun q => q.elim (fun h => uv h.1.symm) (fun h => e.2.1 h.1)
  exact fun q => q.elim (fun h => uv h.1) (fun h => e.1 h.1)

lemma ring_bypass (d : Drop E x) (p : Ring (Bypass E x) u v) : Path (Ring E) u v := by
  rcases p.1 with e|e
  · exact ring_bypass_edge d e p.2
  exact path_flip (fun _ _ t => ring_flip t) (ring_bypass_edge d e (ring_flip p).2)

lemma Cap.bypass [Fintype V] (h : Cap E k) (d : Drop E x) : Cap (Bypass E x) k := by
  intro u
  refine le_trans (card_le_card fun v hv => ?_) (h u)
  obtain ⟨j,p⟩ := mem_region.mp hv
  exact mem_region.mpr ⟨bypass_join d j,path_map (f:=id) (fun _ _ e => ring_bypass d e) p⟩

def Slim (E : V → V → Prop) (ρ : V) (L : ℕ → V) (X : Finset ℕ) :=
  ∀ v, Path E ρ v → Drop E v → ∃ a ∈ X, L a = v

noncomputable def live [Fintype V] (E : V → V → Prop) (ρ : V) :=
  region (Path E ρ)

lemma slim_witness [Fintype V] (g : Real E ρ L X) (hn : X.Nonempty) (table : TableOn T X)
    (h : Meets E L T) (c : Cap E k) (budget : mass E ≤ r) :
    ∃ F σ, Real F σ L X ∧ Slim F σ L X ∧ Meets F L T ∧ Cap F k ∧ mass F ≤ r := by
  classical
  induction eq : (live E ρ).card using Nat.strong_induction_on generalizing E ρ with
  | ind n ih =>
    by_cases t : Slim E ρ L X
    · exact ⟨_,_,g,t,h,c,budget⟩
    unfold Slim at t
    push Not at t
    obtain ⟨x,path,d,hidden⟩ := t
    obtain ⟨σ,sx,p,q⟩ := real_bypass g d hn hidden
    have lt : (live (Bypass E x) σ).card < n := by
      rw [← eq]
      apply card_lt_card
      refine ⟨fun _ hv => mem_region.mpr (p.trans (bypass_back (mem_region.mp hv))),?_⟩
      intro sub
      have u := mem_region.mp (sub (mem_region.mpr path))
      rcases u.cases_tail with e|⟨_,_,e⟩
      · exact sx e.symm
      exact e.2.1 rfl
    refine ih _ lt q ?_ (c.bypass d) ((mass_bypass d).trans budget) rfl
    intro a ha
    have v := table a ha
    exact seen_bypass g.toFrame d (h a ha) (hidden _ v.1) (hidden _ v.2.1)

end HybridBudget
