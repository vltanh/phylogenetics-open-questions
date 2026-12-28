import LinearCFI.Neighbours

/-!
Recognition uses only ordinary graph adjacency and the labelled leaves.
The input isomorphism is not assumed to preserve blocks, middle vertices,
port pairs, or a gadget colouring. Those facts are forced along the chain.
-/
namespace LinearCFI
variable {m : ℕ}

theorem LeafIso.parent_fixed {c d : Block m → Bool} (f : LeafIso c d) (x : Label m) :
    f.index (leafParent x) = leafParent x := by
  have h := (f.adjacency (labelVertex x) (leafParent x)).mp
    ((leaf_neighbour c x _).mpr rfl)
  rw [f.labels x] at h
  exact (leaf_neighbour d x _).mp h

theorem LeafIso.third_fixed {c d : Block m → Bool} (f : LeafIso c d)
    (a b e t : Vertex m) (ha : f.index a=a) (hb : f.index b=b) (he : f.index e=e)
    (htb : t≠b) (hte : t≠e) (hat : Adj c a t)
    (hneighbours : ∀u, Adj d a u → u=b ∨ u=e ∨ u=t) : f.index t=t := by
  have h := (f.adjacency a t).mp hat
  rw [ha] at h
  rcases hneighbours _ h with h | h | h
  · exact False.elim (htb (f.index.injective (h.trans hb.symm)))
  · exact False.elim (hte (f.index.injective (h.trans he.symm)))
  · exact h

def FixedBlock (f : LeafIso (evenCharge m) (oddCharge m)) (v : Block m) : Prop :=
  f.index (vertexAt v 0)=vertexAt v 0 ∧ f.index (vertexAt v 1)=vertexAt v 1 ∧
  f.index (vertexAt v 2)=vertexAt v 2 ∧ f.index (vertexAt v 3)=vertexAt v 3 ∧
  f.index (vertexAt v 6)=vertexAt v 6 ∧ f.index (vertexAt v 7)=vertexAt v 7

theorem first_block_fixed (f : LeafIso (evenCharge m) (oddCharge m)) :
    FixedBlock f (first m) := by
  let v := first m
  have hr : isRight v=false := (first_flags (m := m)).2
  have hc : oddCharge m v=false := hr
  have h4 : f.index (vertexAt v 4)=vertexAt v 4 := f.parent_fixed (.inr false)
  have h5 : f.index (vertexAt v 5)=vertexAt v 5 := f.labels (.inr false)
  have h8 : f.index (vertexAt v 8)=vertexAt v 8 := f.parent_fixed (.inl v)
  have h9 : f.index (vertexAt v 9)=vertexAt v 9 := f.labels (.inl v)
  have h0 : f.index (vertexAt v 0)=vertexAt v 0 := by
    apply common_l0_z (oddCharge m) v
    · have h := (f.adjacency (vertexAt v 4) (vertexAt v 0)).mp
        (adj_symm _ ((same_block_adj _ v 0 4).mpr (local_fixed_l_edge _ _ _)))
      simpa only [h4] using h
    · have h := (f.adjacency (vertexAt v 8) (vertexAt v 0)).mp
        (adj_symm _ ((same_block_adj _ v 0 8).mpr (local_fixed_z_edge _ _ _)))
      simpa only [h8] using h
  have h1 : f.index (vertexAt v 1)=vertexAt v 1 := by
    apply f.third_fixed (vertexAt v 4) (vertexAt v 0) (vertexAt v 5) (vertexAt v 1) h4 h0 h5
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (first_l0_neighbours (evenCharge m) _).mpr (Or.inr (Or.inl rfl))
    · intro u hu
      simpa only [or_left_comm, or_comm, or_assoc] using
        (first_l0_neighbours (oddCharge m) u).mp hu
  have h2 : f.index (vertexAt v 2)=vertexAt v 2 := by
    apply f.third_fixed (vertexAt v 8) (vertexAt v 0) (vertexAt v 9) (vertexAt v 2) h8 h0 h9
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (z_neighbours (evenCharge m) v _).mpr (Or.inr (Or.inl rfl))
    · intro u hu
      simpa only [or_left_comm, or_comm, or_assoc] using (z_neighbours _ v u).mp hu
  have h6 : f.index (vertexAt v 6)=vertexAt v 6 := by
    apply f.third_fixed (vertexAt v 0) (vertexAt v 4) (vertexAt v 8) (vertexAt v 6) h0 h4 h8
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (m0_neighbours (evenCharge m) v rfl _).mpr (Or.inr (Or.inr rfl))
    · intro u hu; exact (m0_neighbours _ v hc u).mp hu
  have h3 : f.index (vertexAt v 3)=vertexAt v 3 := by
    apply first_triple (oddCharge m) hc
    · have h := (f.adjacency (vertexAt v 1) (vertexAt v 3)).mp
        ((m1_neighbours (evenCharge m) v hr rfl _).mpr (Or.inr (Or.inl rfl)))
      simpa only [h1] using h
    · have ha : Adj (evenCharge m) (vertexAt v 2) (vertexAt v 3) := by
        rw [same_block_adj, show isLeft v=true from (first_flags (m := m)).1, hr]
        exact (local_m2_first 3).mpr (Or.inl rfl)
      simpa only [h2] using (f.adjacency (vertexAt v 2) (vertexAt v 3)).mp ha
    · have ha : Adj (evenCharge m) (vertexAt v 6) (vertexAt v 3) := by
        rw [same_block_adj]
        exact (local_r0_even _ _ _).mpr (Or.inr (Or.inl rfl))
      simpa only [h6] using (f.adjacency (vertexAt v 6) (vertexAt v 3)).mp ha
  have h7 : f.index (vertexAt v 7)=vertexAt v 7 := by
    apply f.third_fixed (vertexAt v 1) (vertexAt v 4) (vertexAt v 3) (vertexAt v 7) h1 h4 h3
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (m1_neighbours (evenCharge m) v hr rfl _).mpr (Or.inr (Or.inr rfl))
    · intro u hu; exact (m1_neighbours _ v hr hc u).mp hu
  exact ⟨h0,h1,h2,h3,h6,h7⟩

theorem next_left_fixed (f : LeafIso (evenCharge m) (oddCharge m))
    (v w : Block m) (hvw : v.val+1=w.val) (hf : FixedBlock f v) :
    f.index (vertexAt w 4)=vertexAt w 4 ∧ f.index (vertexAt w 5)=vertexAt w 5 := by
  rcases hf with ⟨h0,h1,h2,h3,h6,h7⟩
  have hc : oddCharge m v=false := (before_last (by have := w.isLt; omega)).2
  constructor
  · apply f.third_fixed (vertexAt v 6) (vertexAt v 0) (vertexAt v 3) (vertexAt w 4) h6 h0 h3
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (right0_neighbours (evenCharge m) v w hvw rfl _).mpr (Or.inr (Or.inr rfl))
    · intro u hu; exact (right0_neighbours _ v w hvw hc u).mp hu
  · apply f.third_fixed (vertexAt v 7) (vertexAt v 1) (vertexAt v 2) (vertexAt w 5) h7 h1 h2
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (right1_neighbours (evenCharge m) v w hvw rfl _).mpr (Or.inr (Or.inr rfl))
    · intro u hu; exact (right1_neighbours _ v w hvw hc u).mp hu

theorem next_block_fixed (f : LeafIso (evenCharge m) (oddCharge m))
    (w v : Block m) (hwv : w.val+1=v.val) (hv : v.val < m + 1) (hf : FixedBlock f w) :
    FixedBlock f v := by
  obtain ⟨h4,h5⟩ := next_left_fixed f w v hwv hf
  rcases hf with ⟨_,_,_,_,hw6,hw7⟩
  have h8 : f.index (vertexAt v 8)=vertexAt v 8 := f.parent_fixed (.inl v)
  have hr := (before_last hv).1
  have hc := (before_last hv).2
  have hp : 0<v.val := by omega
  have h0 : f.index (vertexAt v 0)=vertexAt v 0 := by
    apply common_l0_z (oddCharge m) v
    · have h := (f.adjacency (vertexAt v 4) (vertexAt v 0)).mp
        ((left0_neighbours (evenCharge m) v w hwv _).mpr (Or.inl rfl))
      simpa only [h4] using h
    · have h := (f.adjacency (vertexAt v 8) (vertexAt v 0)).mp
        ((z_neighbours (evenCharge m) v _).mpr (Or.inl rfl))
      simpa only [h8] using h
  have h2 : f.index (vertexAt v 2)=vertexAt v 2 := by
    apply common_l1_z (oddCharge m) v hp
    · have h := (f.adjacency (vertexAt v 5) (vertexAt v 2)).mp
        ((left1_neighbours (evenCharge m) v w hwv _).mpr (Or.inl rfl))
      simpa only [h5] using h
    · have h := (f.adjacency (vertexAt v 8) (vertexAt v 2)).mp
        ((z_neighbours (evenCharge m) v _).mpr (Or.inr (Or.inl rfl)))
      simpa only [h8] using h
  have h1 : f.index (vertexAt v 1)=vertexAt v 1 := by
    apply f.third_fixed (vertexAt v 4) (vertexAt v 0) (vertexAt w 6) (vertexAt v 1) h4 h0 hw6
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (left0_neighbours (evenCharge m) v w hwv _).mpr (Or.inr (Or.inl rfl))
    · intro u hu
      simpa only [or_left_comm,or_comm,or_assoc] using (left0_neighbours _ v w hwv u).mp hu
  have h3 : f.index (vertexAt v 3)=vertexAt v 3 := by
    apply f.third_fixed (vertexAt v 5) (vertexAt v 2) (vertexAt w 7) (vertexAt v 3) h5 h2 hw7
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (left1_neighbours (evenCharge m) v w hwv _).mpr (Or.inr (Or.inl rfl))
    · intro u hu
      simpa only [or_left_comm,or_comm,or_assoc] using (left1_neighbours _ v w hwv u).mp hu
  have h6 : f.index (vertexAt v 6)=vertexAt v 6 := by
    apply f.third_fixed (vertexAt v 0) (vertexAt v 4) (vertexAt v 8) (vertexAt v 6) h0 h4 h8
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (m0_neighbours (evenCharge m) v rfl _).mpr (Or.inr (Or.inr rfl))
    · intro u hu; exact (m0_neighbours _ v hc u).mp hu
  have h7 : f.index (vertexAt v 7)=vertexAt v 7 := by
    apply f.third_fixed (vertexAt v 1) (vertexAt v 4) (vertexAt v 3) (vertexAt v 7) h1 h4 h3
      (by simp [vertexAt]) (by simp [vertexAt])
    · exact (m1_neighbours (evenCharge m) v hr rfl _).mpr (Or.inr (Or.inr rfl))
    · intro u hu; exact (m1_neighbours _ v hr hc u).mp hu
  exact ⟨h0,h1,h2,h3,h6,h7⟩

theorem blocks_before_last_fixed (f : LeafIso (evenCharge m) (oddCharge m))
    (v : Block m) (hv : v.val < m + 1) : FixedBlock f v := by
  have h : ∀ i, ∀ hi : i < m + 2, i < m + 1 → FixedBlock f ⟨i,hi⟩ := by
    intro i
    induction i with
    | zero => intro hi _; simpa [first] using first_block_fixed f
    | succ i ih =>
        intro hi hlt
        let w : Block m := ⟨i,by omega⟩
        exact next_block_fixed f w ⟨i+1,hi⟩ rfl hlt (ih w.isLt (by omega))
  exact h v.val v.isLt hv

/-- Nonisomorphism of the actual simple labelled graphs, without a colouring
or a block-preserving premise. -/
theorem no_leaf_iso (m : ℕ) :
    ¬ Nonempty (LeafIso (evenCharge m) (oddCharge m)) := by
  rintro ⟨f⟩
  let w : Block m := ⟨m,by omega⟩
  let v := last m
  have hw : FixedBlock f w := blocks_before_last_fixed f w (by dsimp [w]; omega)
  obtain ⟨h4,_⟩ := next_left_fixed f w v rfl hw
  have h8 : f.index (vertexAt v 8)=vertexAt v 8 := f.parent_fixed (.inl v)
  have h6 : f.index (vertexAt v 6)=vertexAt v 6 := f.parent_fixed (.inr true)
  have h0 : f.index (vertexAt v 0)=vertexAt v 0 := by
    apply common_l0_z (oddCharge m) v
    · have h := (f.adjacency (vertexAt v 4) (vertexAt v 0)).mp
        ((left0_neighbours (evenCharge m) v w rfl _).mpr (Or.inl rfl))
      simpa only [h4] using h
    · have h := (f.adjacency (vertexAt v 8) (vertexAt v 0)).mp
        ((z_neighbours (evenCharge m) v _).mpr (Or.inl rfl))
      simpa only [h8] using h
  have h := (f.adjacency (vertexAt v 0) (vertexAt v 6)).mp
    ((m0_neighbours (evenCharge m) v rfl _).mpr (Or.inr (Or.inr rfl)))
  rw [h0,h6,same_block_adj] at h
  have hr : isRight v=true := (last_flags (m := m)).2
  have hc : oddCharge m v=true := hr
  rw [hr,hc] at h
  exact local_odd_obstruction (isLeft v) h

end LinearCFI
