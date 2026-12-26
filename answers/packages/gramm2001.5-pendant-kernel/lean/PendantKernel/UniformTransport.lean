module
public import PendantKernel.Uniform
@[expose] public section
namespace PendantKernel

theorem quad_cycle (a b c d : Nat) : ({a,b,c,d} : Finset Nat) = {b,c,a,d} := by
  ext x; simp [or_comm,or_left_comm,or_assoc]

theorem quad_rotate (a b c d : Nat) : ({a,b,c,d} : Finset Nat) = {b,c,d,a} := by
  ext x; simp [or_comm,or_left_comm,or_assoc]

theorem quad_swap (a b c d : Nat) : ({a,b,c,d} : Finset Nat) = {b,a,c,d} := by
  ext x; simp [or_comm,or_left_comm,or_assoc]

theorem uniform_replace_pair (V M : Finset Nat) (Q : Table) (wf : wellFormed V Q)
    (sub : M ⊆ V) (uniform : Uniform V M Q) (a A b c d : Nat)
    (ha : a ∈ M) (hA : A ∈ M) (hb : b ∈ V\M) (hc : c ∈ V\M) (hd : d ∈ V\M)
    (nd : [b,c,d].Nodup) :
    same Q {a,b,c,d} b c ↔ same Q {A,b,c,d} b c := by
  have hnd (x : Nat) (hx : x ∈ M) : [b,c,x,d].Nodup := by
    have neq : b ≠ c ∧ b ≠ d ∧ c ≠ d := by simpa [and_assoc] using nd
    have bx : b ≠ x := by intro h; subst x; exact (Finset.mem_sdiff.mp hb).2 hx
    have cx : c ≠ x := by intro h; subst x; exact (Finset.mem_sdiff.mp hc).2 hx
    have dx : d ≠ x := by intro h; subst x; exact (Finset.mem_sdiff.mp hd).2 hx
    simp [neq.1,neq.2.1,neq.2.2,bx,cx,Ne.symm dx]
  have hsub (x : Nat) (hx : x ∈ M) : ({b,c,x,d} : Finset Nat) ⊆ V := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨(Finset.mem_sdiff.mp hb).1,(Finset.mem_sdiff.mp hc).1,sub hx,(Finset.mem_sdiff.mp hd).1⟩
  have first := same_complement V Q wf b c a d (hnd a ha) (hsub a ha)
  have last := same_complement V Q wf b c A d (hnd A hA) (hsub A hA)
  have ndu : [d,b,c].Nodup := by
    simpa [and_assoc,and_comm,and_left_comm,ne_comm] using nd
  have middle := uniform a ha A hA d hd b hb c hc ndu
  have p1 : ({b,c,a,d} : Finset Nat) = {a,b,c,d} := (quad_cycle a b c d).symm
  have p2 : ({b,c,A,d} : Finset Nat) = {A,b,c,d} := (quad_cycle A b c d).symm
  have p3 : ({a,d,b,c} : Finset Nat) = {a,b,c,d} := by
    ext x; simp [or_comm,or_left_comm,or_assoc]
  have p4 : ({A,d,b,c} : Finset Nat) = {A,b,c,d} := by
    ext x; simp [or_comm,or_left_comm,or_assoc]
  rw [p1] at first
  rw [p2] at last
  rw [p3,p4] at middle
  exact first.trans (middle.trans last.symm)

/-- Four independent group-member replacements preserve the prescribed pairing. -/
theorem uniform_transport (V : Finset Nat) (Q : Table) (wf : wellFormed V Q)
    (blocks : Fin 4 → Finset Nat) (sub : ∀ i, blocks i ⊆ V)
    (sep : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (uniform : ∀ i, Uniform V (blocks i) Q)
    (x y : Fin 4 → Nat) (hx : ∀ i, x i ∈ blocks i) (hy : ∀ i, y i ∈ blocks i) :
    same Q {x 0,x 1,x 2,x 3} (x 0) (x 1) ↔
      same Q {y 0,y 1,y 2,y 3} (y 0) (y 1) := by
  have outside (i j : Fin 4) (hne : i ≠ j) (z : Nat) (hz : z ∈ blocks j) :
      z ∈ V\blocks i := by
    exact Finset.mem_sdiff.mpr ⟨sub j hz, fun h => Finset.disjoint_left.mp (sep i j hne) h hz⟩
  have three (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (a b c : Nat) (ha : a ∈ blocks i) (hb : b ∈ blocks j) (hc : c ∈ blocks k) :
      [a,b,c].Nodup := by
    have ab : a ≠ b := by intro h; subst b; exact Finset.disjoint_left.mp (sep i j hij) ha hb
    have ac : a ≠ c := by intro h; subst c; exact Finset.disjoint_left.mp (sep i k hik) ha hc
    have bc : b ≠ c := by intro h; subst c; exact Finset.disjoint_left.mp (sep j k hjk) hb hc
    simp [ab,ac,bc]
  have s0 := uniform 0 (x 0) (hx 0) (y 0) (hy 0)
    (x 1) (outside 0 1 (by decide) _ (hx 1))
    (x 2) (outside 0 2 (by decide) _ (hx 2))
    (x 3) (outside 0 3 (by decide) _ (hx 3))
    (three 1 2 3 (by decide) (by decide) (by decide) _ _ _ (hx 1) (hx 2) (hx 3))
  have raw1 := uniform 1 (x 1) (hx 1) (y 1) (hy 1)
    (y 0) (outside 1 0 (by decide) _ (hy 0))
    (x 2) (outside 1 2 (by decide) _ (hx 2))
    (x 3) (outside 1 3 (by decide) _ (hx 3))
    (three 0 2 3 (by decide) (by decide) (by decide) _ _ _ (hy 0) (hx 2) (hx 3))
  rw [quad_swap (x 1) (y 0) (x 2) (x 3),quad_swap (y 1) (y 0) (x 2) (x 3)] at raw1
  have s1 : same Q {y 0,x 1,x 2,x 3} (y 0) (x 1) ↔
      same Q {y 0,y 1,x 2,x 3} (y 0) (y 1) :=
    (same_symm Q _ _ _).trans (raw1.trans (same_symm Q _ _ _))
  have s2 := uniform_replace_pair V (blocks 2) Q wf (sub 2) (uniform 2)
    (x 2) (y 2) (y 0) (y 1) (x 3) (hx 2) (hy 2)
    (outside 2 0 (by decide) _ (hy 0)) (outside 2 1 (by decide) _ (hy 1))
    (outside 2 3 (by decide) _ (hx 3))
    (three 0 1 3 (by decide) (by decide) (by decide) _ _ _ (hy 0) (hy 1) (hx 3))
  rw [quad_cycle (x 2) (y 0) (y 1) (x 3),quad_cycle (y 2) (y 0) (y 1) (x 3)] at s2
  have s3 := uniform_replace_pair V (blocks 3) Q wf (sub 3) (uniform 3)
    (x 3) (y 3) (y 0) (y 1) (y 2) (hx 3) (hy 3)
    (outside 3 0 (by decide) _ (hy 0)) (outside 3 1 (by decide) _ (hy 1))
    (outside 3 2 (by decide) _ (hy 2))
    (three 0 1 2 (by decide) (by decide) (by decide) _ _ _ (hy 0) (hy 1) (hy 2))
  rw [quad_rotate (x 3) (y 0) (y 1) (y 2),quad_rotate (y 3) (y 0) (y 1) (y 2)] at s3
  exact s0.trans (s1.trans (s2.trans s3))

end PendantKernel
