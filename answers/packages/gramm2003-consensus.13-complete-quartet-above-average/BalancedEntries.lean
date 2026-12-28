module
public import RowIndex

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset
variable {X:Type*} [DecidableEq X] [Fintype X] {h r:ℕ}

private def partner (j:Fin 3) : Fin 4 := ⟨j.val+1,by omega⟩
private def exchange (u:Four (Fin h)) (j:Fin 3) : Equiv.Perm (Position h r) :=
  Equiv.swap (cell (r:=r) u 1) (cell u (partner j))

private theorem shifted_cell (u : Four (Fin h)) (j:Fin 3) (i:Fin 4) :
    exchange (r:=r) u j (cell u i)=cell u (Equiv.swap 1 (partner j) i) :=
  ((cell u).injective.map_swap 1 (partner j) i).symm

private theorem fixed_entry (B:Complete X) (e:X≃Position h r) (u:Four (Fin h)) (j:Fin 3) :
    entry B (e.trans (exchange u j)) u=entry B e u := by
  apply B.unique (entry_mem ..) (entry_mem ..)
  rw [entry_sup,entry_sup]
  have eq : labels (e.trans (exchange u j)) u =
      (Equiv.swap 1 (partner j)).toEmbedding.trans (labels e u) := by
    ext i
    change e.symm ((exchange u j).symm (cell u i))=e.symm (cell u (Equiv.swap 1 (partner j) i))
    exact congrArg e.symm (shifted_cell u j i)
  rw [eq,support,support,←map_map]; simp

private theorem finite_sum (σ : Equiv.Perm (Fin 4)) :
    ∑ j:Fin 3, (coeff (tup4 (fun i=>asKind (Equiv.swap 1 (partner j) (σ i))))).natAbs =4 := by
  revert σ
  decide +kernel

private theorem row_sum (B:Complete X) (e:X≃Position h r) (u:Four (Fin h)) :
    ∑ j:Fin 3, |(coeff (kinds (e.trans (exchange u j)) (entry B (e.trans (exchange u j)) u)):ℝ)| =4 := by
  obtain ⟨σ,ord⟩ := reorder _ _ (entry_sup B e u)
  have eq (j : Fin 3) : kinds (e.trans (exchange u j)) (entry B (e.trans (exchange u j)) u) =
      tup4 (fun i=>asKind (Equiv.swap 1 (partner j) (σ i))) := by
    rw [fixed_entry,kinds]
    apply congrArg tup4
    funext i
    rw [ord i]
    change tag (exchange u j (e (e.symm (cell u (σ i)))))=_
    rw [e.apply_symm_apply,shifted_cell]; rfl
  simp only [eq]
  have cast := congrArg ((↑) : ℕ→ℤ) (finite_sum σ)
  push_cast at cast
  exact_mod_cast cast

/-- In a uniformly permuted layout the calibrated four-cohort contrast has
mean absolute coefficient 4/3 for every cell of every complete profile. -/
theorem average_entry (B : Complete X) (u:Four (Fin h)) :
    3*(∑ e:X≃Position h r, |(coeff (kinds e (entry B e u)):ℝ)|) =
      4*(Fintype.card (X≃Position h r):ℝ) := by
  let f (e:X≃Position h r) := |(coeff (kinds e (entry B e u)):ℝ)|
  have rows (e:X≃Position h r) : (∑ j:Fin 3,f (e.trans (exchange u j)))=4 := row_sum B e u
  have perm (j:Fin 3) : ∑ e:X≃Position h r, f (e.trans (exchange u j))=∑ e,f e := by
    let E : (X≃Position h r)≃(X≃Position h r) := {
      toFun:=fun e=>e.trans (exchange u j)
      invFun:=fun e=>e.trans (exchange u j).symm
      left_inv:=by intro e; ext i; simp
      right_inv:=by intro e; ext i; simp }
    exact Equiv.sum_comp E f
  have total := sum_congr (s₁:=@univ (X≃Position h r) _) rfl (fun e _=>rows e)
  rw [sum_comm] at total
  simpa [perm,mul_comm,f] using total

end CompleteQuartets
