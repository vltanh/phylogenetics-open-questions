module

public import SimpleTriplets.CutDefs
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets.Network
open Finset Relation

variable {N : Network} {S A B X U : Taxa} {x y : ℕ}

theorem separation {E : ℕ → ℕ → Prop} (h : ¬connectedOn E S) :
    ∃ A B : Taxa, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ S = A ∪ B ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ E u v := by
  classical
  unfold connectedOn at h
  simp only [not_forall] at h
  obtain ⟨u,hu,v,hv,hn⟩ := h
  let R := ReflTransGen (fun p q => p ∈ S ∧ q ∈ S ∧ E p q)
  let T := S.filter (fun p => R u p)
  refine ⟨T,S \ T,⟨u,mem_filter.mpr ⟨hu,.refl⟩⟩,
    ⟨v,mem_sdiff.mpr ⟨hv,fun hm => hn (mem_filter.mp hm).2⟩⟩,?_,?_,?_⟩
  · exact disjoint_sdiff_self_right
  · exact (union_sdiff_of_subset (filter_subset _ S)).symm
  · intro a ha b hb e
    obtain ⟨ha',pa⟩ := mem_filter.mp ha
    obtain ⟨hb',nb⟩ := mem_sdiff.mp hb
    exact nb (mem_filter.mpr ⟨hb',pa.tail ⟨ha',hb',e⟩⟩)

theorem rim_split (N : Network) (dis : Disjoint A B) :
    (N.rim A).card + (N.rim B).card =
      (N.rim (A ∪ B)).card + 2 * (N.between A B).card := by
  have weight (p : ℕ × ℕ → Prop) [DecidablePred p] :
      (N.arcs.filter p).card = ∑ e ∈ N.arcs, if p e then 1 else 0 := by
    simp [sum_boole]
  unfold rim between
  rw [weight,weight,weight,weight,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  have da := fun (ha : a ∈ A) => disjoint_left.mp dis ha
  have db := fun (hb : b ∈ A) => disjoint_left.mp dis hb
  by_cases aA : a ∈ A <;> by_cases aB : a ∈ B <;>
    by_cases bA : b ∈ A <;> by_cases bB : b ∈ B <;>
    simp_all [crosses]

private theorem cross_path (con : connectedOn N.adj S) (sub : S ⊆ A ∪ B)
    (dis : Disjoint A B) (hx : x ∈ S) (ax : x ∈ A) (hy : y ∈ S) (by' : y ∈ B) :
    ∃ e ∈ N.between A B, e.1 ∈ S ∧ e.2 ∈ S := by
  by_contra hn
  have ha : y ∈ A := by
    have path := con x hx y hy
    clear by' hy
    induction path with
    | refl => exact ax
    | @tail u v _ step ih =>
      obtain ⟨hu,hv,uv⟩ := step
      have au : u ∈ A := ih
      rcases mem_union.mp (sub hv) with av|bv
      · exact av
      rcases uv with uv|vu
      · exact False.elim (hn ⟨(u,v),mem_filter.mpr ⟨uv,Or.inl ⟨au,bv⟩⟩,hu,hv⟩)
      · exact False.elim (hn ⟨(v,u),mem_filter.mpr ⟨vu,Or.inr ⟨au,bv⟩⟩,hv,hu⟩)
  exact disjoint_left.mp dis ha by'

private theorem across_one (hf : N.support U) (sub : U ⊆ A ∪ B) (dis : Disjoint A B)
    (one : (N.between A B).card ≤ 1)
    {e : ℕ × ℕ} (he : e ∈ N.between A B)
    (hx : x ∈ U) (ax : x ∈ A) (hy : y ∈ U) (by' : y ∈ B) {p : ℕ} (hp : p ∈ U)
    (ep : p = e.1 ∨ p = e.2) : x = p ∨ y = p := by
  by_contra hn
  obtain ⟨f,hf',h1,h2⟩ := cross_path (N := N) (hf.2.2 p hp) ((erase_subset _ _).trans sub) dis
    (mem_erase.mpr ⟨fun h => hn (Or.inl h),hx⟩) ax
    (mem_erase.mpr ⟨fun h => hn (Or.inr h),hy⟩) by'
  have ef := card_le_one_iff.mp one he hf'
  subst f
  rcases ep with ep|ep
  · exact (mem_erase.mp h1).1 ep.symm
  · exact (mem_erase.mp h2).1 ep.symm

theorem uncut_side (hf : N.support U) (h3 : 3 ≤ U.card) (sub : U ⊆ A ∪ B)
    (dis : Disjoint A B) (one : (N.between A B).card ≤ 1) : U ⊆ A ∨ U ⊆ B := by
  by_cases ua : U ⊆ A
  · exact Or.inl ua
  by_cases ub : U ⊆ B
  · exact Or.inr ub
  obtain ⟨x,hx,nx⟩ := not_subset.mp ub
  obtain ⟨y,hy,ny⟩ := not_subset.mp ua
  have ax := (mem_union.mp (sub hx)).resolve_right nx
  have by' := (mem_union.mp (sub hy)).resolve_left ny
  obtain ⟨e,he,e1,e2⟩ := cross_path (N := N) hf.2.1 sub dis hx ax hy by'
  have pair {a b : ℕ} (ha : a ∈ U) (aa : a ∈ A) (hb : b ∈ U) (bb : b ∈ B) :
      a ∈ ({e.1,e.2} : Taxa) ∧ b ∈ ({e.1,e.2} : Taxa) := by
    have p := across_one hf sub dis one he ha aa hb bb e1 (Or.inl rfl)
    have q := across_one hf sub dis one he ha aa hb bb e2 (Or.inr rfl)
    have ne : e.1 ≠ e.2 := by
      intro eq
      rcases (mem_filter.mp he).2 with h|h
      · exact disjoint_left.mp dis h.1 (eq.symm ▸ h.2)
      · exact disjoint_left.mp dis h.1 (eq ▸ h.2)
    simp only [mem_insert,mem_singleton]
    rcases p with p|p <;> rcases q with q|q <;> grind
  have small : U ⊆ {e.1,e.2} := by
    intro t ht
    rcases mem_union.mp (sub ht) with h|h
    · exact (pair ht h hy by').1
    · exact (pair hx ax ht h).2
  have := (card_le_card small).trans card_le_two
  omega

theorem whole_split (hs : N.whole (A ∪ B)) (dis : Disjoint A B)
    (one : (N.between A B).card ≤ 1) : N.whole A ∧ N.whole B := by
  constructor
  · intro U us h3 hu x hx ax
    have sub := hs U us h3 hu x hx (mem_union_left _ ax)
    exact (uncut_side hu h3 sub dis one).resolve_right (fun h => disjoint_left.mp dis ax (h hx))
  · intro U us h3 hu x hx bx
    have sub := hs U us h3 hu x hx (mem_union_right _ bx)
    exact (uncut_side hu h3 sub dis one).resolve_left (fun h => disjoint_left.mp dis (h hx) bx)

theorem between_comm (N : Network) (A B : Taxa) : N.between A B = N.between B A := by
  ext e
  simp only [between,mem_filter]
  tauto

theorem no_edges (hn : ∀ u ∈ A, ∀ v ∈ B, ¬ N.adj u v) : N.between A B = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ h
  obtain ⟨arc,h|h⟩ := mem_filter.mp h
  · exact hn a h.1 b h.2 (Or.inl arc)
  · exact hn b h.1 a h.2 (Or.inr arc)

end SimpleTriplets.Network
