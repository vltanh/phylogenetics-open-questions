module
public import StackOrientation.Wiring
@[expose] public noncomputable section
namespace StackOrientation

variable {C : Type} {N : ℕ}

variable (hn : 0 < N) (σ : Equiv.Perm (Occ C)) (pos : Occ C → Bool) (idx : Pin C ≃ Fin N)

theorem three_ports {α : Type} {f : Fin 3 → α}
    (a : f 0 ≠ f 1) (b : f 0 ≠ f 2) (c : f 1 ≠ f 2) : Function.Injective f := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm a,Ne.symm b,Ne.symm c]

theorem distinct_ports (x : Hub C N) : Function.Injective (cable σ pos idx x) := by
  rcases x with ⟨i,a⟩|⟨i,a⟩|⟨j,a⟩
  · fin_cases a <;> apply three_ports <;> simp [cable,plug,supply,loopNode]
    all_goals try simp only [Fin.ext_iff]
    all_goals try omega
    all_goals split <;> simp [Fin.ext_iff]
  · fin_cases a <;> apply three_ports <;> simp [cable,plug,loopNode,supply,terminal]
    all_goals split <;> simp
  fin_cases a <;> apply three_ports <;> simp [cable,plug,loopNode,terminal]

include hn

theorem supply_return (i : Fin N) (a k : Fin 3) :
    reciprocal (cable σ pos idx) hn (supply i a) k := by
  fin_cases a <;> fin_cases k <;>
    simp [reciprocal,cable,plug,supply,loopNode,Fin.exists_fin_succ,start]
  · by_cases z : i.val = 0
    · simp [z,Fin.ext_iff]
    have b : i.val - 1 + 1 < N := by omega
    simp [z,b,Fin.ext_iff]
    omega
  · have e := idx.apply_symm_apply i
    have w : idx ((idx.symm i).1,(idx.symm i).2) = i := e
    cases q : (idx.symm i).2 <;> simp [q] at w ⊢ <;> exact w
  by_cases b : i.val + 1 < N <;> simp [b]

theorem ring_return (i : Occ C) (a : Fin 4) (k : Fin 3) :
    reciprocal (cable σ pos idx) hn (loopNode i a) k := by
  fin_cases a <;> fin_cases k <;>
    simp [reciprocal,cable,plug,supply,loopNode,terminal,Fin.exists_fin_succ]
  all_goals cases b : pos i <;> simp
  all_goals rcases i with ⟨j,o⟩; fin_cases o <;> simp_all

theorem clause_return (j : C) (a : Fin 5) (k : Fin 3) :
    reciprocal (cable σ pos idx) hn (terminal j a) k := by
  fin_cases a <;> fin_cases k <;>
    simp [reciprocal,cable,plug,supply,loopNode,terminal,Fin.exists_fin_succ]
  all_goals split <;> simp_all

theorem wiring_valid : validCables (cable σ pos idx) hn := by
  refine ⟨by simp [cable,start,supply],?_,distinct_ports σ pos idx,?_,?_⟩
  · exact ⟨supply ⟨N-1,by omega⟩ 2,2,by simp [cable,supply]; omega⟩
  · rintro (⟨i,a⟩|⟨i,a⟩|⟨j,a⟩) k
    · exact supply_return hn σ pos idx i a k
    · exact ring_return hn σ pos idx i a k
    exact clause_return hn σ pos idx j a k
  intro S seed rule
  have chain (i : Fin N) : supply i 0 ∈ S := by
    rcases i with ⟨i,h⟩
    induction i with
    | zero => exact seed
    | succ i ih =>
      have lt : i < N := by omega
      have z : supply ⟨i,lt⟩ 2 ∈ S := (rule _ 2 _ rfl).mp (ih lt)
      apply (rule _ 2 _ _).mp z
      simp [cable,supply,h]
  have feed (i : Fin N) (a : Fin 3) : supply i a ∈ S := by
    fin_cases a
    · exact chain _
    · exact (rule _ 1 _ rfl).mp (chain i)
    exact (rule _ 2 _ rfl).mp (chain i)
  have circ (i : Occ C) (a : Fin 4) : loopNode i a ∈ S := by
    have x : loopNode i 0 ∈ S :=
      (rule _ 0 _ rfl).mpr (feed (idx (i,false)) 1)
    have y : loopNode i 1 ∈ S := (rule _ 1 _ rfl).mp x
    have z : loopNode i 2 ∈ S := (rule _ 2 _ rfl).mp y
    fin_cases a
    · exact x
    · exact y
    · exact z
    exact (rule _ 1 _ rfl).mp z
  rintro (⟨i,a⟩|⟨i,a⟩|⟨j,a⟩)
  · exact feed i a
  · exact circ i a
  have x : terminal j 0 ∈ S :=
    (rule _ 0 _ rfl).mpr (circ (j,0) (if pos (j,0) then 2 else 3))
  have y : terminal j 3 ∈ S := (rule _ 1 _ rfl).mp x
  have z : terminal j 4 ∈ S := (rule _ 1 _ rfl).mp y
  fin_cases a
  · exact x
  · exact (rule _ 1 _ rfl).mp z
  · exact (rule _ 2 _ rfl).mp z
  · exact y
  exact z

end StackOrientation
