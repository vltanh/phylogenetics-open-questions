module

public import LocusQuartets.RootBirthVotes

@[expose] public noncomputable section

namespace LocusQuartets.Root.Birth

open scoped Classical
open Kingman

variable {a b i j m S : ℕ} {t l r : Tree}

theorem fixed (h : i ∈ lineages a ↔ j ∈ lineages a) : permute (Equiv.swap i j) a = a := by
  apply lineages.injective
  rw [permute_lineages]
  ext k
  obtain ⟨x,rfl⟩ := (Equiv.swap i j).surjective k
  rw [show Equiv.swap i j x = (Equiv.swap i j).toEmbedding x from rfl,Finset.mem_map',
    Equiv.coe_toEmbedding]
  by_cases hi : x = i
  · rwa [hi,Equiv.swap_apply_left]
  by_cases hj : x = j
  · rw [hj,Equiv.swap_apply_right]
    exact h.symm
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem relabel_nodes (σ : Equiv.Perm ℕ) (t : Tree) :
    (relabel σ t).nodes = t.nodes.image (relabel σ) := by
  induction t with
  | leaf => simp [Tree.nodes,relabel]
  | join l r hl hr =>
    rw [Tree.nodes,Finset.image_insert,Finset.image_union,← hl,← hr,relabel]
    unfold orderedJoin
    split
    · rfl
    · rw [Tree.nodes,Finset.union_comm]

theorem mem_permute (σ : Equiv.Perm ℕ) (i m : ℕ) :
    σ i ∈ lineages (permute σ m) ↔ i ∈ lineages m := by
  rw [permute_lineages]
  exact Finset.mem_map' σ.toEmbedding

theorem free_relabel (σ : Equiv.Perm ℕ) (h4 : σ 4 = 4) :
    Free (σ i) (σ j) (relabel σ t) ↔ Free i j t := by
  have he (m : ℕ) : 4 ∈ lineages (permute σ m) ↔ 4 ∈ lineages m := by
    simpa only [h4] using mem_permute σ 4 m
  rw [Free,relabel_nodes]
  simp only [Finset.exists_mem_image, relabel_mask, mem_permute, he]
  rfl

theorem free_swap (t : Tree) (i j : ℕ) (h4 : Equiv.swap i j 4 = 4) :
    Free i j (relabel (Equiv.swap i j) t) ↔ Free i j t := by
  have he := free_relabel (t := t) (i := j) (j := i) (Equiv.swap i j) h4
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right] at he
  rw [he]
  exact exists_congr fun _ => and_congr_right fun _ => and_left_comm

/-- Either the daughter is absent, both permuted mothers are absent,
or there is a clade separating the mothers from the daughter. -/
def Safe (i j : ℕ) (t : Tree) : Prop :=
  4 ∉ lineages t.mask ∨ (i ∉ lineages t.mask ∧ j ∉ lineages t.mask) ∨ Free i j t

private theorem Safe.children (h : Safe i j (.join l r))
    (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (hl : l.On l.mask) (hr : r.On r.mask) :
    Safe i j l ∧ Safe i j r ∧
      ((4 ∉ lineages l.mask ∧ 4 ∉ lineages r.mask) ∨
       (i ∈ lineages l.mask ↔ j ∈ lineages l.mask) ∧
       (i ∈ lineages r.mask ↔ j ∈ lineages r.mask)) := by
  by_cases ha : 4 ∉ lineages (Tree.join l r).mask
  · rw [Tree.mask,lineages_union,Finset.mem_union,not_or] at ha
    exact ⟨.inl ha.1,.inl ha.2,.inl ha⟩
  rcases h.resolve_left ha with ⟨hi,hj⟩ | ⟨v,hv,hi,hj,hv4⟩
  · rw [Tree.mask,lineages_union,Finset.mem_union,not_or] at hi hj
    exact ⟨.inr (.inl ⟨hi.1,hj.1⟩),.inr (.inl ⟨hi.2,hj.2⟩),
      .inr ⟨iff_of_false hi.1 hj.1,iff_of_false hi.2 hj.2⟩⟩
  rw [Tree.nodes,Finset.mem_insert,Finset.mem_union] at hv
  rcases hv with rfl|h₁|h₂
  · exact (ha hv4).elim
  · have fi := (hl.node h₁).2 hi
    have fj := (hl.node h₁).2 hj
    have ni := Finset.disjoint_left.mp hd fi
    have nj := Finset.disjoint_left.mp hd fj
    exact ⟨.inr (.inr ⟨v,h₁,hi,hj,hv4⟩),.inr (.inl ⟨ni,nj⟩),
      .inr ⟨iff_of_true fi fj,iff_of_false ni nj⟩⟩
  · have fi := (hr.node h₂).2 hi
    have fj := (hr.node h₂).2 hj
    have ni := Finset.disjoint_right.mp hd fi
    have nj := Finset.disjoint_right.mp hd fj
    exact ⟨.inr (.inl ⟨ni,nj⟩),.inr (.inr ⟨v,h₂,hi,hj,hv4⟩),
      .inr ⟨iff_of_false ni nj,iff_of_true fi fj⟩⟩

private theorem spec_unaffected (hd : Disjoint (lineages a) (lineages b))
    (h4 : Equiv.swap i j 4 = 4)
    (he : (4 ∉ lineages a ∧ 4 ∉ lineages b) ∨
      (i ∈ lineages a ↔ j ∈ lineages a) ∧ (i ∈ lineages b ↔ j ∈ lineages b)) :
    spec (maternal S) (permute (Equiv.swap i j) a) (permute (Equiv.swap i j) b) =
      spec (maternal S) a b := by
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hmem (m : ℕ) : 4 ∈ lineages (permute (Equiv.swap i j) m) ↔ 4 ∈ lineages m := by
      simpa only [h4] using mem_permute (Equiv.swap i j) 4 m
    have hd' : Disjoint (lineages (permute (Equiv.swap i j) a))
        (lineages (permute (Equiv.swap i j) b)) := by
      rw [bit_disjoint, ← permute_and, (bit_disjoint _ _).mp hd, permute_zero]
    apply Bool.eq_iff_iff.mpr
    rw [spec_maternal hd',spec_maternal hd]
    simp only [Clear,hmem,ha,hb,false_implies,and_self]
  · rw [fixed ha,fixed hb]

/-- At a fork with the daughter below it, the swapped mothers stay in
the same child. All other forks have the speciation tag. -/
theorem Safe.fork (h : Safe i j (.join l r))
    (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (hl : l.On l.mask) (hr : r.On r.mask) (h4 : Equiv.swap i j 4 = 4) :
    Safe i j l ∧ Safe i j r ∧
    spec (maternal S) (permute (Equiv.swap i j) l.mask) (permute (Equiv.swap i j) r.mask) =
      spec (maternal S) l.mask r.mask := by
  obtain ⟨h₁,h₂,h₃⟩ := h.children hd hl hr
  exact ⟨h₁,h₂,spec_unaffected hd h4 h₃⟩

end LocusQuartets.Root.Birth
