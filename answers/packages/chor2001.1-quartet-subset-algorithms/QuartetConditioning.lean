module

public import QuartetAlgorithms
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Conflict graph equivalence, ternary class decomposition and the ranked union identity. -/
@[expose] public section
namespace QuartetAlgorithms
open Finset

structure WeightedQuartet (α : Type*) where
  taxon : Fin 4 ↪ α
  weight : Fin 3 → ℤ

variable {α : Type*} [DecidableEq α]

def WeightedQuartet.freeAt (q : WeightedQuartet α) (I : Finset α) : Finset (Fin 4) :=
  univ.filter fun i => q.taxon i ∈ I

def conflict (qs : List (WeightedQuartet α)) (x y : α) : Prop :=
  ∃ q ∈ qs, ∃ u v, u ≠ v ∧ q.taxon u = x ∧ q.taxon v = y ∧ ¬ crossEqual q.weight u v

/-- On a list of weighted taxon quartets, an independent set meets each informative
support in at most two labels, and each two-label intersection preserves the crossed weights. -/
theorem independent_iff (qs : List (WeightedQuartet α)) (I : Finset α) :
    (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ conflict qs x y) ↔
    ∀ q ∈ qs, (¬(∀ i j, q.weight i = q.weight j) → (q.freeAt I).card ≤ 2) ∧
      ((q.freeAt I).card = 2 → ∀ u ∈ q.freeAt I, ∀ v ∈ q.freeAt I, u ≠ v → crossEqual q.weight u v) := by
  constructor
  · intro ind q hq
    have ok (u) (hu : u ∈ q.freeAt I) (v) (hv : v ∈ q.freeAt I) (ne : u ≠ v) :
        crossEqual q.weight u v := by
      by_contra bad
      exact ind _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2 (fun e => ne (q.taxon.injective e))
        ⟨q,hq,u,v,ne,rfl,rfl,bad⟩
    refine ⟨fun informative => ?_, fun _ => ok⟩
    by_contra! h
    exact informative (neutral_of_independent_triple q.weight _ h ok)
  · rintro rule _ hx _ hy _ ⟨q,hq,u,v,ne,rfl,rfl,bad⟩
    have hu : u ∈ q.freeAt I := mem_filter.mpr ⟨mem_univ _,hx⟩
    have hv : v ∈ q.freeAt I := mem_filter.mpr ⟨mem_univ _,hy⟩
    have hl : 1 < (q.freeAt I).card := one_lt_card.mpr ⟨u,hu,v,hv,ne⟩
    have informative : ¬∀ i j, q.weight i = q.weight j := fun flat =>
      bad (fun i j _ _ => flat i j)
    have hupp := (rule q hq).1 informative
    exact bad ((rule q hq).2 (by omega) u hu v hv ne)

/-- The cardinal lower bound for an independent set, proved from Turán's theorem.
    The manuscript's minimum-degree algorithm constructs one with this size guarantee. -/
theorem independent_size [Fintype α] [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ I : Finset α, G.IsIndepSet I ∧ (Fintype.card α)^2 ≤
      I.card * (Fintype.card α + 2 * G.edgeFinset.card) := by
  classical
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨I,hI.isIndepSet,?_⟩
  rw [hI.card_eq]
  let n := Fintype.card α
  let a := G.indepNum
  have np : 0 < n := Fintype.card_pos
  have ap : 0 < a := by
    dsimp [a]
    rw [← SimpleGraph.cliqueNum_compl]
    exact (SimpleGraph.cliqueNum_ne_zero_of_finite _).pos
  have free : Gᶜ.CliqueFree (a+1) := by
    intro t h
    have le := h.isClique.card_le_cliqueNum
    rw [h.card_eq,SimpleGraph.cliqueNum_compl] at le
    exact Nat.not_succ_le_self a le
  have bound : 2*a*Gᶜ.edgeFinset.card ≤ (a-1)*n^2 :=
    (Nat.mul_le_mul_left _ free.card_edgeFinset_le).trans SimpleGraph.mul_turanNumber_le
  have complement : 2*G.edgeFinset.card + 2*Gᶜ.edgeFinset.card = n*(n-1) := by
    rw [← G.sum_degrees_eq_twice_card_edges,← Gᶜ.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_add_distrib]
    have together (v : α) : G.degree v + Gᶜ.degree v = n-1 := by
      rw [G.degree_compl]
      have := G.degree_lt_card_verts v
      dsimp [n]
      omega
    simp [together,n]
  change n^2 ≤ a*(n+2*G.edgeFinset.card)
  have an : a-1+1=a := by omega
  have nn : n-1+1=n := by omega
  nlinarith only [bound,congrArg (a*·) complement,congrArg (·*n^2) an,congrArg (a*n*·) nn]

/-- A unit row with positions 01|23. The four opposite-side pairs are its raw conflicts. -/
abbrev Vote (α : Type*) := Fin 4 ↪ α

def unitQuartet (q : Vote α) : WeightedQuartet α := ⟨q, ![1,0,0]⟩

def crossEdges (q : Vote α) : Finset (Sym2 α) :=
  {s(q 0,q 2), s(q 0,q 3), s(q 1,q 2), s(q 1,q 3)}

def rowEdges : List (Vote α) → Finset (Sym2 α)
  | [] => ∅
  | q :: qs => crossEdges q ∪ rowEdges qs

theorem row_edges_card (qs : List (Vote α)) : (rowEdges qs).card ≤ 4 * qs.length := by
  induction qs with
  | nil => simp [rowEdges]
  | cons q qs ih =>
    have le : (crossEdges q).card ≤ 4 := by
      unfold crossEdges
      calc
        _ ≤ _ := card_insert_le ..
        _ ≤ _ := Nat.add_le_add_right (card_insert_le ..) 1
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le ..) 1) 1
        _ = 4 := by simp
    have := card_union_le (crossEdges q) (rowEdges qs)
    simp only [rowEdges,List.length_cons]
    omega

private theorem row_edge_mem (q : Vote α) (qs : List (Vote α)) (h : q ∈ qs) :
    crossEdges q ⊆ rowEdges qs := by
  induction qs with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with rfl|hr
    · exact subset_union_left
    · exact (ih hr).trans subset_union_right

private theorem unit_conflict_edge (q : Vote α) (u v : Fin 4) (ne : u ≠ v)
    (bad : ¬crossEqual (unitQuartet q).weight u v) : s(q u,q v) ∈ crossEdges q := by
  have same : ∀ i j : Fin 4, i ≠ j → ¬crossEqual ![(1:ℤ),0,0] i j →
      (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨
      (j=0 ∧ i=2) ∨ (j=0 ∧ i=3) ∨ (j=1 ∧ i=2) ∨ (j=1 ∧ i=3) := by
    unfold crossEqual
    decide +kernel
  rcases same u v ne bad with h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;>
    simp [crossEdges]

/-- Every list of unit votes admits enough free labels, with no prior assumption on its graph. -/
theorem sparse_vote_free_set [Fintype α] [Nonempty α] (qs : List (Vote α)) :
    ∃ I : Finset α, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬conflict (qs.map unitQuartet) x y) ∧
       (Fintype.card α)^2 ≤ I.card * (Fintype.card α + 8 * qs.length) := by
  classical
  let G := SimpleGraph.fromEdgeSet (rowEdges qs : Set (Sym2 α))
  let : DecidableRel G.Adj := Classical.decRel _
  let : Fintype G.edgeSet := G.fintypeEdgeSet
  obtain ⟨I,ind,bound⟩ := independent_size G
  have es : @SimpleGraph.edgeFinset α G G.fintypeEdgeSet ⊆ rowEdges qs := by
    intro e he
    have hm : e ∈ G.edgeSet := (@SimpleGraph.mem_edgeFinset α G e G.fintypeEdgeSet).mp he
    change e ∈ (SimpleGraph.fromEdgeSet (rowEdges qs : Set (Sym2 α))).edgeSet at hm
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hm
    exact hm.1
  refine ⟨I,?_,bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))⟩
  · rintro x hx y hy ne ⟨q,hq,u,v,uv,ex,ey,bad⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    have eq : s(x,y) = s(t u,t v) := by rw [← ex, ← ey]; rfl
    apply (G.isIndepSet_iff.mp ind) hx hy ne
    apply (SimpleGraph.fromEdgeSet_adj _).mpr
    refine ⟨?_,ne⟩
    rw [eq]
    exact row_edge_mem t qs ht (unit_conflict_edge t u v uv bad)
  · calc
      _ ≤ 2*(4*qs.length) := Nat.mul_le_mul_left 2 ((card_le_card es).trans (row_edges_card qs))
      _ = 8*qs.length := by omega

inductive LocalTerm (α : Type*) where
  | constant (value : ℤ)
  | one (v : α) (weight : Fin 3 → ℤ)
  | pair (u v : α) (P : Fin 3 → Fin 3 → ℤ) (symmetric : ∀ i j, P i j = P j i)

namespace LocalTerm
omit [DecidableEq α]
def value (c : α → Fin 3) : LocalTerm α → ℤ
  | .constant z => z
  | .one v w => w (c v)
  | .pair u v P _ => P (c u) (c v)

def fixed : LocalTerm α → ℤ
  | .constant z => 2*z
  | _ => 0

def inClass (i : Fin 3) (member : α → Bool) : LocalTerm α → ℤ
  | .constant _ => 0
  | .one v w => if member v then 2*w i else 0
  | .pair u v P _ => (if member u then unary P i else 0) + (if member v then unary P i else 0) +
                      (if member u && member v then diagonal P i else 0)

theorem decompose (t : LocalTerm α) (c : α → Fin 3) :
    2*t.value c = t.fixed + ∑ i, t.inClass i (fun v => decide (c v = i)) := by
  cases t with
  | constant z => simp [fixed,inClass,value]
  | one v w => simp [fixed,inClass,value]
  | pair u v P symm =>
    simp only [value,fixed,zero_add]
    rw [pair_separates P symm]
    simp only [inClass]
    have three (a : Fin 3) : a=0 ∨ a=1 ∨ a=2 := by omega
    rcases three (c u) with hu|hu|hu <;> rcases three (c v) with hv|hv|hv <;>
      simp [hu,hv,Fin.sum_univ_succ] <;> ring

/-- The sum of all twice-scaled branch terms is a constant plus one function of each color class. -/
theorem sum_decompose {J : Type*} (s : Finset J) (terms : J → LocalTerm α) (c : α → Fin 3) :
    2 * (∑ j ∈ s, (terms j).value c) = (∑ j ∈ s, (terms j).fixed) +
      ∑ i, ∑ j ∈ s, (terms j).inClass i (fun v => decide (c v = i)) := by
  simp_rw [mul_sum, decompose, sum_add_distrib]
  rw [sum_comm (s := s)]

end LocalTerm

/-- At the output rank, only disjoint pairs in the union convolution survive. -/
theorem ranked_union_diagonal (S : Finset α) (f g : Finset α → ℤ) :
    (∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
      if A ∪ B = S ∧ A.card+B.card=S.card then f A*g B else 0) =
      ∑ A ∈ S.powerset, f A*g (S\A) := by
  apply sum_congr rfl
  intro A ha
  have sub := mem_powerset.mp ha
  have eq (B) (hB : B ∈ S.powerset) :
      (if A ∪ B = S ∧ A.card+B.card=S.card then f A*g B else 0) =
      (if B=S\A then f A*g B else 0) := by
    simp only [rank_filter_complement sub (mem_powerset.mp hB)]
  rw [sum_congr rfl eq]
  simp [mem_powerset.mpr sdiff_subset]

end QuartetAlgorithms
