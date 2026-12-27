module

public import OutgroupRestriction.ProfileDefs
public import OutgroupRestriction.Arms
public import OutgroupRestriction.Graph

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

variable {L B I M : Type*} [DecidableEq L]

private lemma meet_pair {x y : L} {P Q R : Profile L B I}
    (h : SamePair x y P R) (j : SamePair x y Q R) : SamePair x y P Q := by
  refine ⟨h.1.trans j.1.symm,fun i => (h.2.1 i).trans (j.2.1 i).symm,?_⟩
  rcases h.2.2 with h|h <;> rcases j.2.2 with j|j
  · exact .inl ⟨h.1.trans j.1.symm,h.2.trans j.2.symm⟩
  · exact .inr ⟨h.1.trans j.2.symm,h.2.trans j.1.symm⟩
  · exact .inr ⟨h.1.trans j.2.symm,h.2.trans j.1.symm⟩
  exact .inl ⟨h.1.trans j.1.symm,h.2.trans j.2.symm⟩

/-- `lem:orders`. Retaining the terminal labels and any pair takes at most
four labels. Padding uses labels of the same simple piece. -/
theorem pair_sample {L : Type*} [DecidableEq L] (S C : Finset L) (x y : L)
    (size : 4 ≤ S.card) (sub : C ⊆ S) (bound : C.card ≤ 2) :
    ∃ Y ⊆ S, Y.card = 4 ∧ C ⊆ Y ∧ (x ∈ S → x ∈ Y) ∧ (y ∈ S → y ∈ Y) := by
  have H : ((insert x (insert y C)) ∩ S).card ≤ 4 := by
    apply (card_le_card inter_subset_left).trans
    have := card_insert_le y C
    have := card_insert_le x (insert y C)
    omega
  obtain ⟨Y,w,ys,c⟩ := exists_subsuperset_card_eq inter_subset_right H size
  refine ⟨Y,ys,c,?_,fun hx => w (mem_inter.mpr ⟨by simp,hx⟩),
    fun hy => w (mem_inter.mpr ⟨by simp,hy⟩)⟩
  exact fun z hz => w (mem_inter.mpr ⟨by simp [hz],sub hz⟩)

/-- `thm:unmarked`. Terminal deletion counts and four-label observations
determine the profile, including the simultaneous arm exchange. -/
theorem terminal_profile {L B I M : Type*} [DecidableEq L] (S : Finset L)
    (F G : Finset L → M) (count : M → ℕ) (profile : M → Profile L B I)
    (size : 5 ≤ S.card) (fl : TerminalLaws S F count profile)
    (gl : TerminalLaws S G count profile)
    (deletions : ∀ x ∈ S, count (F (S.erase x)) = count (G (S.erase x)))
    (quartets : ∀ Y ⊆ S, Y.card = 4 → F Y = G Y) :
    SameProfile (profile (F S)) (profile (G S)) := by
  obtain ⟨fa,C,cs,v,p,d,hv,rl,deg,arcs,small,term,fc,fp⟩ := fl
  obtain ⟨ga,D,ds,w,r,b,hw,sl,deg',arcs',small',_,gd,gp⟩ := gl
  have budget := source_budget v _ p d hv rl deg arcs
  have budget' := source_budget w _ r b hw sl deg' arcs'
  have cc : C.card ≤ 2 := by omega
  have eq : count (F S) = count (G S) := by omega
  have cd : C = D := by
    ext x
    by_cases hs : x ∈ S
    · rw [fc x hs,gd x hs,deletions x hs,eq]
    exact ⟨fun h => (hs (cs h)).elim,fun h => (hs (ds h)).elim⟩
  subst D
  have pair (x y : L) : SamePair x y (profile (F S)) (profile (G S)) := by
    obtain ⟨Y,ys,yc,cy,ix,iy⟩ := pair_sample S C x y (by omega) cs cc
    have h := fp x y Y ys (by omega) cy ix iy
    rw [quartets Y ys yc] at h
    exact meet_pair h (gp x y Y ys (by omega) cy ix iy)
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < S.card by omega)
  refine ⟨(pair x x).1,?_,exchangeable_arms _ _ _ _ fa ga (fun x y => (pair x y).2.2)⟩
  funext i
  exact directed_order _ _ (fun x y => (pair x y).2.1 i)

end OutgroupRestrictionProof
