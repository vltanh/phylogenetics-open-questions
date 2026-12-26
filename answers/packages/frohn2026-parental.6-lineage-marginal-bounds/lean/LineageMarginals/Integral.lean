module

public import LineageMarginals.Projection
public import LineageMarginals.Lift

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


open scoped Classical

def belowNodes (N : Network) (v : ℕ) : Finset ℕ :=
  N.nodes.filter (Relation.TransGen (arcRel N.arcs) v)

lemma children_iff : i ∈ N.children v ↔ (v,i) ∈ N.arcs := by
  simp [Network.children]

lemma source_internal (he : (i,v) ∈ N.arcs) : i ∈ N.internal := by
  have hn := arc_nodes he
  have hd : 0 < N.outDegree i := card_pos.mpr ⟨_,children_iff.mpr he⟩
  exact mem_sdiff.mpr ⟨hn.1,fun h => hd.ne' (mem_filter.mp h).2⟩

lemma target_nonroot (h : N.Binary) (he : (i,v) ∈ N.arcs) : v ≠ N.root := by
  intro hh
  subst v
  exact (card_pos.mpr ⟨_,parent_iff.mpr he⟩).ne' h.1

lemma smaller_list (ht : N.Binary) (he : (i,v) ∈ N.arcs) :
    (belowNodes N v).card < (belowNodes N i).card := by
  refine card_lt_card ⟨?_,?_⟩
  · intro j hj
    obtain ⟨hn,hr⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hn,Relation.TransGen.head he hr⟩
  intro h
  have hv : v ∈ belowNodes N i := mem_filter.mpr ⟨(arc_nodes he).2,.single he⟩
  exact ht.2.2.1 v (mem_filter.mp (h hv)).2

theorem native_positive (N : Network) (ht : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (p : PPS) (integral : Bool) (hf : p.feasible N S label integral)
    (v : ℕ) (hv : v ∈ N.internal) : 1 ≤ p.mass S v := by
  induction v using (measure (fun v => (belowNodes N v).card)).wf.induction with
  | h v ih =>
    obtain ⟨hn,hl⟩ := mem_sdiff.mp hv
    obtain ⟨u,hu,hd⟩ := ht.2 v hn (fun he => hl (mem_filter.mpr ⟨hn,he⟩))
    have he := children_iff.mp hu
    by_cases hh : u ∈ N.leaves
    · exact (hf.2.2.2.2 (v,u) he hh).2.2.1
    have hi : u ∈ N.internal := mem_sdiff.mpr ⟨(arc_nodes he).2,hh⟩
    have h₁ := hf.2.1 u (mem_erase.mpr ⟨target_nonroot ht.1 he,hi⟩)
    have hs : N.parents u = {v} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (parent_iff.mpr he))
        (by rw [card_singleton];exact hd.le)).symm
    rw [hs,sum_singleton] at h₁
    exact (ih u (smaller_list ht.1 he) hi).trans h₁

def decodePPS (N : Network) (S : Finset ℕ) (label : ℕ → ℕ) (p : PPS) : Configuration :=
  (N.nodes ×ˢ S).filter fun z => if z.1 ∈ N.leaves then z.2 = label z.1 else p.a z.1 z.2 = 1

variable {p : PPS}

lemma decode_support : decodePPS N S label p ∈ support S N.nodes :=
  support_iff.mpr (filter_subset _ _)

lemma decode_leaf (p : PPS) (hc : ∀ v ∈ N.leaves, label v ∈ S) (hv : v ∈ N.leaves) :
    (decodePPS N S label p).states v = {label v} := by
  ext s
  simp only [states_iff,decodePPS,mem_filter,mem_product,ite_eq_left hv,mem_singleton]
  exact ⟨And.right,fun h => ⟨⟨(mem_filter.mp hv).1,h.symm ▸ hc v hv⟩,h⟩⟩

lemma decode_state (hv : v ∈ N.internal) {s : ℕ} (hs : s ∈ S) :
    s ∈ (decodePPS N S label p).states v ↔ p.a v s = 1 := by
  obtain ⟨hn,hl⟩ := mem_sdiff.mp hv
  simp only [states_iff,decodePPS,mem_filter,mem_product,ite_eq_right hl,hn,hs,and_self,true_and]

lemma decoded_ind (hf : p.feasible N S label true) (hv : v ∈ N.internal)
    {s : ℕ} (hs : s ∈ S) : ind s ((decodePPS N S label p).states v) = p.a v s := by
  unfold ind
  rcases (hf.1 v hv s hs).2 rfl with h|h <;> simp [decode_state hv hs,h]

lemma decode_mass (hf : p.feasible N S label true) (hv : v ∈ N.internal) :
    (((decodePPS N S label p).states v).card : ℚ) = p.mass S v := by
  rw [← ind_sum (states_sub decode_support v),PPS.mass]
  exact sum_congr rfl fun _ hs => decoded_ind hf hv hs

lemma leaf_incoming (ht : N.Binary) (hr : N.root ∈ N.internal) (hv : v ∈ N.leaves) :
    ∃ i, (i,v) ∈ N.arcs ∧ N.parents v = {i} := by
  have he : v ≠ N.root := fun h => (mem_sdiff.mp hr).2 (h ▸ hv)
  have hi := (ht.2.2.2 v (mem_filter.mp hv).1 he).resolve_right
    (fun h => Nat.zero_ne_one ((mem_filter.mp hv).2.symm.trans h.2))
  obtain ⟨i,h⟩ := card_eq_one.mp hi.1
  exact ⟨i,parent_iff.mp (by rw [h];simp),h⟩

end LineageMarginals
