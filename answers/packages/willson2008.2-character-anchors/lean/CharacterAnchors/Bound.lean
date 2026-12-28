module

public import CharacterAnchors.SearchDefs
public import CharacterAnchors.Witnesses
public import CharacterAnchors.Origins
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {u v : Fin n}

def hybrids (N : Network n) := univ.filter fun v => 2 ≤ (Parents N v).card

def starts (N : Network n) := insert N.root (hybrids N)

lemma mem_hybrids : v ∈ hybrids N ↔ Hybrid N v := by simp [hybrids,Hybrid]

lemma root_parents (g : GraphAxioms N) : Parents N N.root = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun v hv =>
    backward g (parent_iff.mp hv) (g.1 v).1

lemma starts_size (g : GraphAxioms N) : (starts N).card = (hybrids N).card + 1 := by
  rw [starts,card_insert_of_notMem]
  simp [mem_hybrids,Hybrid,root_parents g]

lemma first_fork (g : GraphAxioms N) (x : Fin n) :
    NormalPath N N.root x ∨ ∃ h p q, p ≠ q ∧ Arc N p h ∧ Arc N q h ∧
        NormalPath N N.root p ∧ NormalPath N N.root q := by
  induction eq : (depthSet N x).card using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases hx : Normal N x
    · rcases (g.1 x).1.cases_tail with e|⟨p,_,px⟩
      · exact .inl (e ▸ Relation.ReflTransGen.refl)
      have lt := depth_grows g px
      rw [eq] at lt
      exact (ih _ lt (x:=p) rfl).imp_left fun path => path.tail ⟨px,hx⟩
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (lt_of_not_ge hx)
    have px := parent_iff.mp hp
    have qx := parent_iff.mp hq
    have lp := depth_grows g px
    have lq := depth_grows g qx
    rw [eq] at lp lq
    rcases ih _ lp (x:=p) rfl with rp|found
    · rcases ih _ lq (x:=q) rfl with rq|found
      · exact .inr ⟨x,p,q,pq,px,qx,rp,rq⟩
      exact .inr found
    exact .inr found

lemma hybrid_root_ne (g : GraphAxioms N) (hv : Hybrid N v) : v ≠ N.root := by
  intro e
  rw [Hybrid,e,root_parents g,card_empty] at hv
  omega

lemma fork_witnesses (g : GraphAxioms N) (hx : (hybrids N).Nonempty) :
    ∃ F ⊆ N.observed, F.card = 3 ∧ ∀ a ∈ F, NormalPath N N.root a := by
  obtain ⟨x,hx⟩ := hx
  rcases first_fork g x with rx|⟨h,p,q,pq,ph,qh,rp,rq⟩
  · have he := mem_hybrids.mp hx
    exact (hybrid_root_ne g he (end_hybrid rx he).symm).elim
  obtain ⟨a,ha,pa⟩ := g.2.2.2.2 p
  obtain ⟨b,hb,qb⟩ := g.2.2.2.2 q
  have ar : a ≠ N.root := by
    intro e
    exact distinct_parents g ph qh pq ((normal_path_anc pa).trans (e.symm ▸ (g.1 q).1))
  have br : b ≠ N.root := by
    intro e
    exact distinct_parents g qh ph pq.symm ((normal_path_anc qb).trans (e.symm ▸ (g.1 p).1))
  have ab : a ≠ b := by
    rintro rfl
    rcases normal_cut pa (normal_path_anc qb) with qp|⟨uv,_⟩
    · exact distinct_parents g qh ph pq.symm qp
    exact distinct_parents g ph qh pq (normal_path_anc uv)
  refine ⟨{a,b,N.root},?_,?_,?_⟩
  · simp [insert_subset_iff,ha,hb,g.2.2.1]
  · simp [ab,ar,br]
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact rp.trans pa
  · exact rq.trans qb
  exact .refl

lemma hybrid_capacity (g : GraphAxioms N) : (hybrids N).card ≤ N.observed.card - 3 := by
  rcases (hybrids N).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨F,sub,size,rooted⟩ := fork_witnesses g he
  let f : Fin n → Fin n := fun u => Classical.choose (g.2.2.2.2 u)
  have hf (u : Fin n) : f u ∈ N.observed ∧ NormalPath N u (f u) :=
    Classical.choose_spec (g.2.2.2.2 u)
  rw [← size,← card_sdiff_of_subset sub]
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    have hh := mem_hybrids.mp hx
    refine mem_sdiff.mpr ⟨(hf x).1,fun inF => hybrid_root_ne g hh ?_⟩
    rcases normal_cut (rooted _ inF) (normal_path_anc (hf x).2) with xr|⟨rx,_⟩
    · exact antisymmetric g xr (g.1 x).1
    exact (end_hybrid rx hh).symm
  intro x hx y hy eq
  have yp : NormalPath N y (f x) := eq.symm ▸ (hf y).2
  rcases normal_cut yp (normal_path_anc (hf x).2) with xy|⟨yx,_⟩
  · rcases normal_cut (hf x).2 (normal_path_anc yp) with yx|⟨xy',_⟩
    · exact antisymmetric g xy yx
    exact end_hybrid xy' (mem_hybrids.mp hy)
  exact (end_hybrid yx (mem_hybrids.mp hx)).symm

lemma degree_sum (N : Network n) :
    (∑ v, (Children N v).card) = ∑ v, (Parents N v).card := by
  simp only [Parents,Children,card_filter]
  exact sum_comm

lemma parents_bound (g : GraphAxioms N) (k : AtMostTwo N) :
    (∑ v, (Parents N v).card) + 1 ≤ n + (hybrids N).card := by
  have step (v : Fin n) :
      (Parents N v).card + (if v = N.root then 1 else 0) ≤
      1 + (if 2 ≤ (Parents N v).card then 1 else 0) := by
    have := k v
    by_cases eq : v = N.root
    · simp [eq,root_parents g]
    simp only [ite_eq_right eq]
    split <;> omega
  have s := sum_le_sum (s:=univ) (fun v _ => step v)
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',← card_filter] at s
  simpa [hybrids] using s

lemma children_bound (g : GraphAxioms N) (hn : 1 < n) :
    2*n + 1 ≤ (∑ v, (Children N v).card) + 2*N.observed.card := by
  have hroot : 1 ≤ (Children N N.root).card := by
    have big : 1 < (univ : Finset (Fin n)).card := by simpa
    obtain ⟨v,_,ne⟩ := exists_mem_ne big N.root
    rcases (g.1 v).1.cases_head with eq|⟨w,e,_⟩
    · exact (ne eq.symm).elim
    exact card_pos.mpr ⟨w,child_iff.mpr e⟩
  have step (v : Fin n) :
      2 + (if v = N.root then 1 else 0) ≤
      (Children N v).card + (if v ∈ N.observed then 2 else 0) := by
    by_cases e : v = N.root
    · subst v
      rw [ite_eq_left rfl,ite_eq_left g.2.2.1]
      omega
    rw [ite_eq_right e]
    split
    · omega
    next hv => exact two_children g hv
  have s := sum_le_sum (s:=univ) (fun v _ => step v)
  rw [sum_add_distrib,sum_ite_eq',sum_add_distrib,← sum_filter] at s
  simpa [Nat.mul_comm] using s

lemma marker_bound (h : SimpleHomoplasy N) (pos : PositiveNormals N) :
    ((starts N)ᶜ).card ≤ (signatures N).card := by
  classical
  have good {v : Fin n} (hv : v ∈ (starts N)ᶜ) : (N.origin v).Nonempty := by
    rw [mem_compl,starts,mem_insert,mem_hybrids,Hybrid,not_or] at hv
    exact pos v hv.1 (Nat.le_of_lt_succ (Nat.lt_of_not_ge hv.2))
  let f (v : Fin n) := if z : (N.origin v).Nonempty then Classical.choose z else 0
  have ff {v} (hv : v ∈ (starts N)ᶜ) : f v ∈ N.origin v := by
    rw [show f v = Classical.choose (good hv) from dite_eq_left (good hv)]
    exact Classical.choose_spec (good hv)
  refine card_le_card_of_injOn (fun v => support N (f v)) ?_ ?_
  · intro v hv
    obtain ⟨w,hw⟩ := visible h (h.2.1 _ (ff hv))
    exact mem_image.mpr ⟨f v,mem_biUnion.mpr ⟨w,mem_support.mp hw⟩,rfl⟩
  intro x hx y hy eq
  have mx := origin_meet h (ff hx)
  have my := origin_meet h (ff hy)
  dsimp only at eq
  rw [eq] at mx
  exact antisymmetric h.1 (my.2 _ mx.1) (mx.2 _ my.1)

theorem vertexBounds {n : ℕ} {N : Network n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N) :
    (univ.filter fun v => 2 ≤ (Parents N v).card).card ≤ N.observed.card - 3 ∧
    n ≤ N.observed.card + (N.observed.card - 2) + (N.observed.card - 3) ∧
    n ≤ 1 + (N.observed.card - 3) + (signatures N).card := by
  have a := hybrid_capacity h.1
  refine ⟨a,?_,?_⟩
  · have c := parents_bound h.1 hk
    have obs : 0 < N.observed.card := card_pos.mpr ⟨_,h.1.2.2.1⟩
    by_cases hn : 1 < n
    · have d := children_bound h.1 hn
      rw [degree_sum] at d
      omega
    omega
  have b := starts_size h.1
  have e := card_add_card_compl (starts N)
  rw [Fintype.card_fin] at e
  have f := marker_bound h pos
  omega

namespace Witness

def tight : Network 7 := {
  root := 0
  arcs := {(0,1),(1,2),(1,3),(2,4),(3,5),(2,6),(3,6)}
  observed := {0,4,5,6}
  mutated := ![∅,{1},{1,2},{1,3},{1,2,4},{1,3,5},{1,2,3}]
  origin := ![∅,{1},{2},{3},{4},{5},∅]
}

set_option maxRecDepth 5000 in
lemma tight_graph : GraphAxioms tight := by
  have aux : ShortGraph {tight with observed := univ} ![0,1,2,2,3,3,3] := by
    unfold ShortGraph Timed Arc Normal Parents Children
    decide +kernel
  have g := short_graph aux
  refine ⟨g.1,g.2.1,?_,?_,?_⟩
  · decide +kernel
  · unfold Children
    decide +kernel
  have path : ∀ v, v ∈ tight.observed ∨
      (∃ a ∈ tight.observed, Arc tight v a ∧ Normal tight a) ∨
      (∃ w, Arc tight v w ∧ Normal tight w ∧
        ∃ a ∈ tight.observed, Arc tight w a ∧ Normal tight a) := by
    unfold Arc Normal Parents
    decide +kernel
  intro v
  rcases path v with hv|⟨a,ha,p⟩|⟨w,e,nw,a,ha,p⟩
  · exact ⟨v,hv,.refl⟩
  · exact ⟨a,ha,.single p⟩
  exact ⟨a,ha,.tail (.single ⟨e,nw⟩) p⟩

end Witness

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem attainedBounds :
    ∃ N : Network 7, SimpleHomoplasy N ∧ AtMostTwo N ∧ PositiveNormals N ∧
      N.observed.card = 4 ∧ (signatures N).card = 5 ∧
      (univ.filter fun v => 2 ≤ (Parents N v).card).card = 1 := by
  refine ⟨Witness.tight,⟨Witness.tight_graph,?_⟩,?_⟩
  · unfold MutationalAxioms Normal Hybrid Parents Arc
    decide +kernel
  unfold AtMostTwo PositiveNormals Normal Parents
  decide +kernel

end CharacterAnchors
