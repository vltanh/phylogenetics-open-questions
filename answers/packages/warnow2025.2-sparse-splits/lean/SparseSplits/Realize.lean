module
public import SparseSplits.Graph
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

theorem exists_pick {n r g : ℕ} (N : Graph n r) (h : N.Valid g) : ∃ P, N.pick P := by
  have incoming (v : Vtx n r) (ne : v ≠ N.root) : ∃ u, N.arc u v := by
    have pos : 0 < N.indeg v := by
      by_cases leaf : ∃ i, N.leaf i = v
      · obtain ⟨i,rfl⟩ := leaf
        rw [(h.shape.2.2.1 i).1]
        decide
      by_cases hybrid : ∃ i, N.hybrid i = v
      · obtain ⟨i,rfl⟩ := hybrid
        rw [(h.shape.2.2.2.1 i).1]
        decide
      rw [(h.shape.2.2.2.2.1 v ne (not_exists.mp leaf) (not_exists.mp hybrid)).1]
      decide
    obtain ⟨u,hu⟩ := card_pos.mp pos
    exact ⟨u, (mem_filter.mp hu).2⟩
  have : Nonempty (Vtx n r) := ⟨N.root⟩
  choose! P hp using incoming
  exact ⟨P,hp⟩

section
variable {n r : ℕ} {N : Graph n r} {P : Vtx n r → Vtx n r}
    {v u : Vtx n r}

private lemma below_away (hu : u ≠ N.root) (ne : u ≠ v) :
    N.below P v u ↔ N.below P v (P u) := by
  constructor
  · intro path
    rcases path.cases_tail with e | ⟨a,t,_,ea⟩
    · exact (ne e).elim
    · rwa [ea]
  · exact fun path => path.tail ⟨hu,rfl⟩

private lemma no_return (d : Vtx n r → ℕ)
    (order : ∀ z, z ≠ N.root → d (P z) < d z) (hv : v ≠ N.root) :
    ¬N.below P v (P v) := by
  have weak (z : Vtx n r) (hz : N.below P v z) : d v ≤ d z := by
    induction hz with
    | refl => exact le_rfl
    | tail _ edge ih =>
      exact ih.trans (by rw [← edge.2]; exact (order _ edge.1).le)
  exact fun path => (order v hv).not_ge (weak _ path)

private lemma recover_color (d : Vtx n r → ℕ)
    (order : ∀ z, z ≠ N.root → d (P z) < d z) (hv : v ≠ N.root)
    (state : Vtx n r → Bool)
    (change : ∀ u, u ≠ N.root → (state (P u) ≠ state u ↔ u = v))
    (w : Vtx n r) : state w ≠ state N.root ↔ N.below P v w := by
  induction w using (measure d).wf.induction with
  | h w ih =>
    by_cases hw : w = N.root
    · subst w
      have hr : ¬N.below P v N.root := by
        intro path
        rcases path.cases_tail with e | ⟨_,_,edge⟩
        · exact hv e.symm
        · exact edge.1 rfl
      simp [hr]
    have parent := ih (P w) (order w hw)
    by_cases e : w = v
    · subst w
      have same : state (P v) = state N.root :=
        not_ne_iff.mp (fun ne => no_return d order hv (parent.mp ne))
      have diff := (change v hv).mpr rfl
      rw [same] at diff
      exact iff_of_true diff.symm .refl
    · have same : state (P w) = state w :=
        not_ne_iff.mp (fun ne => e ((change w hw).mp ne))
      rw [below_away hw e, ← same]
      exact parent

end

theorem split_iff_mutation {n r g : ℕ} (N : Graph n r) (h : N.Valid g) (s : Split n) :
    N.displays s ↔ N.oneChange s := by
  obtain ⟨d,order⟩ := h.shape.2.2.2.2.2
  constructor
  · rintro ⟨diff,P,p,v,hv,b,side⟩
    let state (u : Vtx n r) := if N.below P v u then b else !b
    refine ⟨diff,P,p,v,hv,state,?_,?_⟩
    · intro i
      unfold state
      split
      · next e => exact ((side i).mpr e).symm
      · next e => exact (Bool.eq_not_of_ne (fun he => e ((side i).mp he))).symm
    · intro u hu
      by_cases e : u = v
      · subst u
        have no := no_return (P := P) d (fun z hz => order _ _ (p z hz)) hv
        have self : N.below P v v := .refl
        simp [state, no, self]
      · simp [state, below_away hu e, e]
  · rintro ⟨diff,P,p,v,hv,state,tips,change⟩
    refine ⟨diff,P,p,v,hv,!state N.root,fun i => ?_⟩
    rw [Bool.eq_not_iff, ← tips i]
    exact recover_color d (fun z hz => order _ _ (p z hz)) hv state change _

theorem shows_pendant {n r g : ℕ} (N : Graph n r) (h : N.Valid g)
    (i j : Fin n) (diff : i ≠ j) :
    N.displays (fun x => decide (x = i)) := by
  obtain ⟨P,p⟩ := exists_pick N h
  have leaf := h.shape.2.2.1 i
  have ne : N.leaf i ≠ N.root := by
    intro e
    have bad := leaf.1
    rw [e,h.shape.1] at bad
    contradiction
  refine ⟨⟨i,j,by simp [diff.symm]⟩,P,p,N.leaf i,ne,true,fun x => ?_⟩
  rw [decide_eq_true_eq]
  constructor
  · rintro rfl
    exact .refl
  · intro path
    rcases path.cases_head with e | ⟨v,edge,_⟩
    · exact N.leaf.injective e.symm
    · have arc := p v edge.1
      rw [edge.2] at arc
      have pos : 0 < N.outdeg (N.leaf i) :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ v,arc⟩⟩
      rw [leaf.2] at pos
      contradiction

end SparseSplits
