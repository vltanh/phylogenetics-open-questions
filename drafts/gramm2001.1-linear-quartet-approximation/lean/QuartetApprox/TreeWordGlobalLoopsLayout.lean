module
public import QuartetApprox.TreeWordGlobalLoopsData
@[expose] public section
namespace QuartetApprox.TreeWordGlobal.Loops
open WordProgram TreeWordEnumerate

theorem work_shape (b R r : Nat) (hr : r≤R) (j : Fin (registers b R+1)) :
    j∈workRegisters (layers b R r hr) ↔
      ∃ (i : Fin (b+2*r)) (p : Fin 3),j=phase b R p (coordinate b R r hr i) := by
  rw [mem_work]
  constructor
  · rintro ⟨l,hl,hj⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    rcases hj with hj|hj|hj
    · exact ⟨i,0,hj⟩
    · exact ⟨i,1,hj⟩
    · exact ⟨i,2,hj⟩
  · rintro ⟨i,p,rfl⟩
    refine ⟨layer b R r hr i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    fin_cases p <;> simp [layer]

theorem layer_bound_work (b R r : Nat) (hr : r≤R) (i j : Fin (b+2*r)) (p : Fin 3) :
    (layer b R r hr i).bound≠phase b R p (coordinate b R r hr j) := by
  dsimp [layer]
  split_ifs
  · intro he
    have hv := congrArg Fin.val he
    have low := phase_ge56 b R p (coordinate b R r hr j)
    change 45=(phase b R p (coordinate b R r hr j)).val at hv
    omega
  · exact Ne.symm (phase_not_edge b R p (coordinate b R r hr j))

theorem layer_bound_writes (b R r : Nat) (hr : r≤R) (i : Fin (b+2*r)) :
    (layer b R r hr i).bound∉bodyWrites b R := by
  dsimp [layer]
  split_ifs <;> simp only [bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and,loop,edgeBound] <;> simp <;> omega

theorem wellFormed (b R r : Nat) (hr : r≤R) :
    TreeWordEnumerate.WellFormed (layers b R r hr) (bodyWrites b R) := by
  refine ⟨work_nodup b R r hr,?_,?_,?_⟩
  · intro l hl j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨a,p,rfl⟩ := (work_shape b R r hr j).mp hj
    exact layer_bound_work b R r hr i a p
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact layer_bound_writes b R r hr i
  · intro j hj
    obtain ⟨i,p,rfl⟩ := (work_shape b R r hr j).mp hj
    exact phase_not_writes b R p (coordinate b R r hr i)

theorem bound_unchanged (b R : Nat) (final initial : RegisterFile (registers b R))
    (frame : StreamFrame (bodyWrites b R) final initial) :
    final (loop b R 0)=initial (loop b R 0) ∧ final (edgeBound b R)=initial (edgeBound b R) := by
  constructor <;> apply frame <;> simp [bodyWrites,loop,edgeBound] <;> omega

theorem metadata_frame (b R : Nat) (final initial : RegisterFile (registers b R))
    (frame : StreamFrame (bodyWrites b R) final initial) (j : Fin (registers b R+1))
    (hj : j.val=44 ∨ j.val=45 ∨ j.val=49 ∨ j.val=50 ∨ 56≤j.val) : final j=initial j := by
  apply frame
  simp only [bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem bounds_ready (b R r n E : Nat) (hr : r≤R) (regs : RegisterFile (registers b R))
    (hn : regs (loop b R 0)=List.replicate n true)
    (he : regs (edgeBound b R)=List.replicate E true) :
    Bounds (layers b R r hr) (bounds b r n E) regs := by
  simp only [Bounds,layers,bounds,List.ofFn_eq_map,List.forall₂_map_left_iff,
    List.forall₂_map_right_iff,List.forall₂_same]
  intro i _
  dsimp [layer]
  split_ifs <;> assumption

theorem work_ge56 (b R r : Nat) (hr : r≤R) (j : Fin (registers b R+1))
    (hj : j∈workRegisters (layers b R r hr)) : 56≤j.val := by
  obtain ⟨i,p,rfl⟩ := (work_shape b R r hr j).mp hj
  exact phase_ge56 b R p (coordinate b R r hr i)

theorem work_not_edge (b R r : Nat) (hr : r≤R) (j : Fin (registers b R+1))
    (hj : j∈workRegisters (layers b R r hr)) : j≠edgeBound b R := by
  obtain ⟨i,p,rfl⟩ := (work_shape b R r hr j).mp hj
  exact phase_not_edge b R p (coordinate b R r hr i)

theorem work_update_saved (b R r : Nat) (hr : r≤R) (j : Fin (registers b R+1))
    (hj : j∈workRegisters (layers b R r hr)) (regs : RegisterFile (registers b R))
    (word : List Bool) (k : Fin (registers b R+1)) (hk : k.val<56 ∨ k=edgeBound b R) :
    Function.update regs j word k=regs k := by
  apply Function.update_of_ne
  intro he
  rcases hk with hk|rfl
  · have high := work_ge56 b R r hr j hj
    have hv := congrArg Fin.val he
    omega
  · exact work_not_edge b R r hr j hj he.symm

@[simp] theorem layers_length (b R r : Nat) (hr : r≤R) : (layers b R r hr).length=b+2*r := by
  simp [layers]

@[simp] theorem bounds_length (b r n E : Nat) : (bounds b r n E).length=b+2*r := by
  simp [bounds]

end QuartetApprox.TreeWordGlobal.Loops
