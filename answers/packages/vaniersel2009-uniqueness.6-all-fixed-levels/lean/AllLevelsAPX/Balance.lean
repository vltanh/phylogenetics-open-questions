module

public import AllLevelsAPX.Expansion

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def entering (N : Network) (R : Finset ℕ) (v : ℕ) :=
  if v = N.root then 0 else if v ∈ R then 2 else 1

def leaving (R L : Finset ℕ) (v : ℕ) :=
  if v ∈ L then 0 else if v ∈ R then 1 else 2

def rises (N : Network) (d : ℕ → ℕ) (a b : ℕ) :=
  N.toGraph.rel a b ∧ d a < d b

def uphill (N : Network) (d : ℕ → ℕ) :=
  N.arcs.toFinset.filter (fun e => d e.1 < d e.2)

structure Table (N : Network) (n k : ℕ) (B R L : Finset ℕ) (d : ℕ → ℕ) : Prop where
  blob : block N.toGraph B
  root : N.root ∈ B
  regular : N.root ∉ R
  sinks : R ⊆ B
  apart : Disjoint B L
  leaves : (range n).image N.leaf = L
  size : L.card = n
  levels : R.card = k
  vertices : B.card+1 = 2*k+n
  edges : N.arcs.length+1 = B.card+n+k
  live : N.V = (N.arcs.flatMap fun e => [e.1,e.2]).toFinset
  incoming : ∀ v ∈ B ∪ L, entering N R v ≤ ((uphill N d).filter (fun e => e.2 = v)).card
  outgoing : ∀ v ∈ B ∪ L, leaving R L v ≤ (N.arcs.toFinset.filter (fun e => e.1 = v)).card

variable {N : Network} {n k a b c v : ℕ} {B R L : Finset ℕ} {d : ℕ → ℕ}

theorem one_parent (e : rises N d a v) : 1 ≤ ((uphill N d).filter (fun e => e.2 = v)).card :=
  card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr e.1,e.2⟩,rfl⟩⟩

theorem two_parents (f : rises N d a v) (g : rises N d b v) (ne : a ≠ b) :
    2 ≤ ((uphill N d).filter (fun e => e.2 = v)).card := by
  have sub : ({(a,v),(b,v)} : Arcs) ⊆ (uphill N d).filter (fun e => e.2 = v) :=
    insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr f.1,f.2⟩,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr g.1,g.2⟩,rfl⟩))
  simpa [ne] using card_le_card sub

theorem one_child (e : N.toGraph.rel v a) :
    1 ≤ (N.arcs.toFinset.filter (fun e => e.1 = v)).card :=
  card_pos.mpr ⟨_,mem_filter.mpr ⟨List.mem_toFinset.mpr e,rfl⟩⟩

theorem two_children (f : N.toGraph.rel v a) (g : N.toGraph.rel v b) (ne : a ≠ b) :
    2 ≤ (N.arcs.toFinset.filter (fun e => e.1 = v)).card := by
  have sub : ({(v,a),(v,b)} : Arcs) ⊆ N.arcs.toFinset.filter (fun e => e.1 = v) :=
    insert_subset (mem_filter.mpr ⟨List.mem_toFinset.mpr f,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨List.mem_toFinset.mpr g,rfl⟩))
  simpa [ne] using card_le_card sub

theorem full_list (A : List (ℕ × ℕ)) (h : A.length ≤ A.toFinset.card) : A.Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons e A ih =>
    rw [List.length_cons,List.toFinset_cons] at h
    by_cases he : e ∈ A
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr he)] at h
      have := List.toFinset_card_le A
      omega
    rw [card_insert_of_notMem (fun g => he (List.mem_toFinset.mp g))] at h
    exact List.nodup_cons.mpr ⟨he,ih (by omega)⟩

theorem balance {V : Finset ℕ} {E : Arcs} (next : ℕ × ℕ → ℕ) (q : ℕ → ℕ)
    (sub : E ⊆ N.arcs.toFinset) (sum : ∑ i ∈ V, q i = N.arcs.length)
    (bounds : ∀ i ∈ V, q i ≤ (E.filter (fun e => next e = i)).card) :
    N.arcs.Nodup ∧ E = N.arcs.toFinset ∧ (∀ e ∈ N.arcs, next e ∈ V) ∧
      ∀ i ∈ V, q i = (N.arcs.toFinset.filter (fun e => next e = i)).card := by
  have total := sum_le_sum bounds
  rw [sum_card_fiberwise_eq_card_filter, sum] at total
  have cap := List.toFinset_card_le N.arcs
  have top := card_le_card sub
  have inside := card_filter_le E (fun e => next e ∈ V)
  have full : E.filter (fun e => next e ∈ V) = E :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have eq : E = N.arcs.toFinset := eq_of_subset_of_card_le sub (by omega)
  refine ⟨full_list _ (by omega),eq,?_,?_⟩
  · exact fun e he => filter_eq_self.mp full _ (eq.symm ▸ List.mem_toFinset.mpr he)
  · rw [← eq]
    apply (sum_eq_sum_iff_of_le bounds).mp
    rw [sum_card_fiberwise_eq_card_filter,sum]
    omega

namespace Table

variable (t : Table N n k B R L d)

include t

theorem upper_root : N.root ∉ L := disjoint_left.mp t.apart t.root

theorem input_sum : ∑ v ∈ B ∪ L, entering N R v = N.arcs.length := by
  have total := sum_congr (s₁ := B ∪ L) rfl (fun v _ => show
      entering N R v + (if v = N.root then 1 else 0) = 1 + (if v ∈ R then 1 else 0) by
    have := t.regular
    unfold entering
    split_ifs <;> first | decide | grind)
  have top : R ⊆ B ∪ L := t.sinks.trans subset_union_left
  simp only [sum_add_distrib,sum_ite_eq',sum_const,smul_eq_mul,mul_one,sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr top,Nat.cast_id,card_union_of_disjoint t.apart,
    t.size,t.levels,mem_union,t.root,true_or,↓reduceIte] at total
  have := t.edges
  omega

theorem output_sum : ∑ v ∈ B ∪ L, leaving R L v = N.arcs.length := by
  have total := sum_congr (s₁ := B ∪ L) rfl (fun v _ => show
      leaving R L v + (if v ∈ R then 1 else 0) + 2*(if v ∈ L then 1 else 0) = 2 by
    have no : v ∈ R → v ∉ L := fun h => disjoint_left.mp t.apart (t.sinks h)
    unfold leaving
    split_ifs <;> first | decide | grind)
  have top : R ⊆ B ∪ L := t.sinks.trans subset_union_left
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr top,inter_eq_right.mpr (show L ⊆ B ∪ L from subset_union_right),
    Nat.cast_id,card_union_of_disjoint t.apart,t.size,t.levels] at total
  have := t.vertices
  have := t.edges
  omega

theorem table_in : N.arcs.Nodup ∧ uphill N d = N.arcs.toFinset ∧
    (∀ e ∈ N.arcs, e.2 ∈ B ∪ L) ∧ ∀ v ∈ B ∪ L, entering N R v = N.toGraph.indeg v := by
  obtain ⟨nd,eq,into,h⟩ := balance Prod.snd _ (filter_subset ..) t.input_sum t.incoming
  refine ⟨nd,eq,into,?_⟩
  intro v hv
  unfold Graph.indeg
  rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  simpa using h v hv

theorem table_out : (∀ e ∈ N.arcs, e.1 ∈ B ∪ L) ∧
    ∀ v ∈ B ∪ L, leaving R L v = N.toGraph.outdeg v := by
  obtain ⟨nd,_,into,h⟩ := balance Prod.fst _ (Subset.refl _) t.output_sum t.outgoing
  refine ⟨into,?_⟩
  intro v hv
  unfold Graph.outdeg
  rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  simpa using h v hv

end Table

end AllLevelsAPX
