module

public import TreeThresholds.Binarize

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation
open scoped Classical

namespace Census

variable {X V : Type*} [Fintype V] {G : Diagram X V} {u v : V}

noncomputable def count (p : V → Prop) := (univ.filter p).card

lemma zero {p : V → Prop} (h : ¬ ∃ x, p x) : count p = 0 := by
  simp [count,show ∀ v, ¬p v from fun v e => h ⟨v,e⟩]

lemma one {p : V → Prop} (h : Alone p) : count p = 1 := by
  obtain ⟨a,ha,eq⟩ := h
  have t : univ.filter p = {a} := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨eq x,by rintro rfl;exact ha⟩
  rw [count,t,card_singleton]

lemma two {p : V → Prop} (h : Couple p) : count p = 2 := by
  obtain ⟨a,b,ne,ha,hb,eq⟩ := h
  have t : univ.filter p = {a,b} := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    exact ⟨eq x,by rintro (rfl|rfl) <;> assumption⟩
  rw [count,t,card_pair ne]

noncomputable def sites (G : Diagram X V) := univ.filter fun v => ¬ Alone (G.edge v)

noncomputable def terminal [Fintype X] (G : Diagram X V) := univ.image G.leaf

lemma edge_sum (G : Diagram X V) :
    ∑ v, count (G.edge v) = ∑ v, count (fun u => G.edge u v) := by
  have h (p : V → Prop) : count p = ∑ x, if p x then 1 else 0 := by
    rw [← sum_filter]
    simp [count]
  simp only [h]
  exact sum_comm

lemma base_in (root : ∀ w, G.Reach u w)
    (p : (¬ ∃ z, G.edge z v) ∨ Alone (fun z => G.edge z v)) :
    count (fun z => G.edge z v) + (if v = u then 1 else 0) = 1 := by
  by_cases h : v = u
  · subst v
    have none : ¬ ∃ z, G.edge z u := by
      rintro ⟨z,e⟩
      exact (G.lower e).not_ge (reach_rank (root z))
    simp [zero none]
  obtain ⟨w,_,e⟩ := (root v).cases_tail.resolve_left h
  rw [one (p.resolve_left (fun n => n ⟨w,e⟩)),ite_eq_right h]

lemma per_vertex [Fintype X] (root : ∀ w, G.Reach u w) (hb : G.Binary) (v : V) :
    count (G.edge v) + 1 + 2 * (if v ∈ terminal G then 1 else 0) =
    count (fun z => G.edge z v) + (if v = u then 1 else 0) +
      2 * (if v ∈ sites G then 1 else 0) := by
  have leaf : v ∈ terminal G ↔ ¬ ∃ w, G.edge v w := by
    simp [terminal,G.sinks]
  have site : v ∈ sites G ↔ ¬ Alone (G.edge v) := by simp [sites]
  rcases hb.2 v with ⟨hp,hc⟩|⟨hp,hc⟩
  · rw [base_in root hp]
    rcases hc with h|h
    · have k : ¬ Alone (G.edge v) := fun e => by have := one e;rw [zero h] at this;omega
      rw [zero h,ite_eq_left (leaf.mpr h),ite_eq_left (site.mpr k)]
    have h0 : ¬¬ ∃ w, G.edge v w := fun n => by have := two h;rw [zero n] at this;omega
    have h1 : ¬ Alone (G.edge v) := fun e => by have := one e;rw [two h] at this;omega
    rw [two h,ite_eq_right (mt leaf.mp h0),ite_eq_left (site.mpr h1)]
  have ne : v ≠ u := by
    obtain ⟨a,b,_,ha,_⟩ := hp
    rintro rfl
    exact (G.lower ha).not_ge (reach_rank (root a))
  have hn : v ∉ terminal G := fun e => by have := one hc;rw [zero (leaf.mp e)] at this;omega
  rw [two hp,one hc,ite_eq_right ne,ite_eq_right hn,ite_eq_right (show v ∉ sites G from fun h => site.mp h hc)]

lemma formula [Fintype X] (hb : G.Binary) :
    Fintype.card V + 2 * Fintype.card X = 2 * (sites G).card + 1 := by
  obtain ⟨r,root⟩ := hb.1
  have h := sum_congr (s₁:=univ) rfl (fun v _ => per_vertex root hb v)
  have s (A : Finset V) : (∑ v, if v ∈ A then 1 else 0) = A.card := by simp
  have q : (terminal G).card = Fintype.card X := by
    rw [terminal,card_image_of_injective _ G.labels,card_univ]
  simp only [sum_add_distrib,← mul_sum,s,q,sum_const,card_univ,smul_eq_mul,mul_one,edge_sum] at h
  have hr : (∑ v : V, if v = r then 1 else 0) = 1 := by simp
  rw [hr] at h
  omega

end Census

end TreeThresholdsDraft.Proof
