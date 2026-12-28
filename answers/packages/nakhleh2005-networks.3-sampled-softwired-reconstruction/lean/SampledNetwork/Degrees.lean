module

public import SampledNetwork.Exits

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j : X} {τ : V → ℕ}
namespace Network


def retics (N : Network V X) : Finset V := univ.filter N.retic

def ends (N : Network V X) : Finset V :=
  univ.filter fun u => N.retic u ∧ ∃ v, N.arc u v ∧ N.indegree v = 1

def splits (N : Network V X) : Finset V :=
  univ.filter fun u => ¬N.retic u ∧ 0 < N.outdegree u

def arcs (N : Network V X) : Finset (V × V) := univ.filter fun e => N.arc e.1 e.2

lemma edge_sums (N : Network V X) :
    N.arcs.card = ∑ u, N.outdegree u ∧ N.arcs.card = ∑ u, N.indegree u := by
  have eq : N.arcs.card = ∑ u, ∑ v, if N.arc u v then (1:ℕ) else 0 := by
    unfold arcs
    rw [← Fintype.sum_prod_type' (f := fun u v => if N.arc u v then (1:ℕ) else 0),
      sum_boole,Nat.cast_id]
  constructor
  · rw [eq]
    exact sum_congr rfl fun u _ => by rw [sum_boole,Nat.cast_id]; rfl
  rw [eq,sum_comm]
  exact sum_congr rfl fun u _ => by rw [sum_boole,Nat.cast_id]; rfl

namespace binary

variable (h : N.binary)
include h

lemma shape (v : V) : (v = N.root ∧ N.indegree v = 0 ∧ N.outdegree v = 2) ∨
    (v ≠ N.root ∧ N.indegree v = 1 ∧ N.outdegree v = 0) ∨
    (v ≠ N.root ∧ N.indegree v = 1 ∧ N.outdegree v = 2) ∨
    (v ≠ N.root ∧ N.indegree v = 2 ∧ N.outdegree v = 1) := by
  by_cases eq : v = N.root
  · subst v
    exact .inl ⟨rfl,h.2.2.1,h.root_out⟩
  right
  by_cases a : N.outdegree v = 0
  · obtain ⟨i,rfl⟩ := (h.leaf_iff _).mp a
    exact .inl ⟨eq,h.leaf_in _,a⟩
  exact .inr ((h.degrees eq (Nat.pos_of_ne_zero a)).imp (And.intro eq) (And.intro eq))

lemma total_degrees [Fintype X] :
    Fintype.card V + 1 = 2 * Fintype.card X + 2 * N.retics.card ∧
    N.arcs.card + 2 = 2 * Fintype.card X + 3 * N.retics.card ∧
    N.splits.card + 1 = Fintype.card X + N.retics.card := by
  have inp (v : V) : N.indegree v + (if v = N.root then 1 else 0) =
      1 + (if N.retic v then 1 else 0) := by
    rcases h.shape v with ⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩ <;> simp [retic,e,a,h.2.2.1]
  have out (v : V) : N.outdegree v =
      2 * (if ¬N.retic v ∧ 0 < N.outdegree v then 1 else 0) +
        (if N.retic v then 1 else 0) := by
    rcases h.shape v with ⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩ <;> simp [retic,a,b]
  have partition (v : V) : (if N.outdegree v = 0 then 1 else 0) +
      (if N.retic v then 1 else 0) + (if ¬N.retic v ∧ 0 < N.outdegree v then 1 else 0) = 1 := by
    rcases h.shape v with ⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩ <;> simp [retic,a,b]
  have count : (univ.filter (fun x => N.outdegree x = 0)).card = Fintype.card X := by
    have eq : univ.filter (fun x => N.outdegree x = 0) = univ.image N.leaf := by
      ext v
      simp [h.leaf_iff]
    rw [eq,card_image_of_injective _ N.leaf.injective,card_univ]
  have i := sum_congr (s₁ := univ) rfl fun v _ => inp v
  have o := sum_congr (s₁ := univ) rfl fun v _ => out v
  have p := sum_congr (s₁ := univ) rfl fun v _ => partition v
  rw [sum_add_distrib,sum_add_distrib,← N.edge_sums.2,sum_ite_eq',ite_eq_left (mem_univ _),
    sum_const,card_univ,smul_eq_mul,mul_one,sum_boole,Nat.cast_id] at i
  rw [sum_add_distrib,← mul_sum,← N.edge_sums.1,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id] at o
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    sum_boole,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id,Nat.cast_id,count] at p
  change N.arcs.card + 1 = Fintype.card V + N.retics.card at i
  change N.arcs.card = 2 * N.splits.card + N.retics.card at o
  change Fintype.card X + N.retics.card + N.splits.card = Fintype.card V at p
  omega

lemma end_bound [Fintype X] : N.ends.card + 1 ≤ Fintype.card X := by
  let P := univ.filter (fun v => N.indegree v = 1)
  have count : P.card + 1 + N.retics.card = Fintype.card V := by
    have part (v : V) : (if N.indegree v = 1 then 1 else 0) +
        (if v = N.root then 1 else 0) + (if N.retic v then 1 else 0) = 1 := by
      rcases h.shape v with ⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩ <;> simp [retic,e,a,h.2.2.1]
    have s := sum_congr (s₁ := univ) rfl fun v _ => part v
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
      sum_ite_eq',ite_eq_left (mem_univ _),sum_boole,sum_boole,Nat.cast_id,Nat.cast_id] at s
    exact s
  let U := N.ends ∪ N.splits
  have pick (x : ↥U) : ∃ y, N.arc x.val y ∧ N.indegree y = 1 := by
    rcases mem_union.mp x.property with m|m
    · exact (mem_filter.mp m).2.2
    exact h.tree_arc (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
  choose f hf of' using pick
  have le : U.attach.card ≤ P.card := by
    refine card_le_card_of_injOn f (fun x _ => mem_filter.mpr ⟨mem_univ _,of' x⟩) ?_
    intro x _ y _ eq
    exact Subtype.ext (one_pa (of' x) (hf x) (eq.symm ▸ hf y))
  have dis : Disjoint N.ends N.splits := disjoint_left.mpr
    fun _ x y => (mem_filter.mp y).2.1 (mem_filter.mp x).2.1
  rw [card_attach,show U.card = _ from card_union_of_disjoint dis] at le
  obtain ⟨v,_,r⟩ := h.total_degrees
  omega

lemma end_in_block (n : N.retic u) :
    ∃ v ∈ N.ends, N.block v = N.block u := by
  obtain ⟨v,e⟩ := h.exit u
  induction e with
  | last nv => exact (nv n).elim
  | @next x y z nx a d ih =>
    rcases h.child_cases a with one|r
    · exact ⟨x,mem_filter.mpr ⟨mem_univ _,nx,y,a,one⟩,rfl⟩
    have no : ¬N.bridge x y := by
      intro b
      have := b.normal h
      unfold retic at r
      omega
    obtain ⟨u,m,eq⟩ := ih r
    exact ⟨u,m,eq.trans (block_eq (nonbridge a no))⟩

lemma retic_bound [DecidableEq V] [Fintype X] {k : ℕ} (level : N.levelAtMost k) :
    N.retics.card ≤ k * (Fintype.card X - 1) := by
  have sub : N.retics ⊆ N.ends.biUnion (fun v => (N.block v).filter N.retic) := by
    intro x hx
    have n := (mem_filter.mp hx).2
    obtain ⟨v,hv,eq⟩ := h.end_in_block n
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨eq.symm ▸ N.block_self _,n⟩⟩
  refine le_trans (card_le_card sub) (le_trans card_biUnion_le ?_)
  calc
    _ ≤ ∑ _ ∈ N.ends, k := sum_le_sum fun _ _ => level _ (N.block_in _)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (by have := h.end_bound; omega)

end binary

lemma binaryTreeChild.retics_small [Fintype X] (h : N.binaryTreeChild) :
    N.retics.card + 1 ≤ Fintype.card X := by
  have sub : N.retics ⊆ N.ends := by
    intro x hx
    have r := (mem_filter.mp hx).2
    have pos : 0 < N.outdegree x := by rw [h.core.retic_out r]; decide
    exact mem_filter.mpr ⟨mem_univ _,r,h.tree_child pos⟩
  exact le_trans (Nat.add_le_add_right (card_le_card sub) _) h.core.end_bound

end Network

end

end SampledNetwork
