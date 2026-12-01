module
public import QuartetApprox.TreeWordClassify
public import QuartetApprox.MachineWordRuns
@[expose] public section
namespace QuartetApprox.TreeWordConstant
open WordProgram
variable {K : Nat}

/-- Prepend a fixed literal bit word using only finite-control push
instructions. Fixed source parameters may be compiled into this table. -/
def program (word : List Bool) (register : Fin (K+1)) : WordProgram K (Fin (word.length+1)) where
  start := ⟨word.length,by omega⟩
  code q := if h : q.val=0 then .halt else
    .push register word[q.val-1] (.mk (q.val-1) (by omega))

theorem eval_prefix (word : List Bool) (register : Fin (K+1)) (count : Nat)
    (enough : count ≤ word.length) (r : RegisterFile K) :
    (program word register).eval (count+1) ⟨⟨count,by omega⟩,r⟩=
      some ⟨0,Function.update r register (word.take count++r register)⟩ := by
  induction count generalizing r with
  | zero =>
    have hu : Function.update r register (word.take 0++r register)=r := by simp
    simp [hu,eval,step,program]
  | succ count ih =>
    have hc : count<word.length := by omega
    have h := ih (by omega) (Function.update r register (word[count]::r register))
    have ht := List.take_succ_eq_append_getElem (l := word) (i := count) hc
    have hf : Function.update (Function.update r register (word[count]::r register)) register
        (word.take count++(Function.update r register (word[count]::r register)) register)=
        Function.update r register (word.take (count+1)++r register) := by
      rw [Function.update_self,Function.update_idem,ht,List.append_assoc]
      rfl
    rw [hf] at h
    have hz : count+1≠0 := by omega
    rw [show (program word register).eval ((count+1)+1) ⟨⟨count+1,by omega⟩,r⟩=
      (program word register).eval (count+1)
        ⟨⟨count,by omega⟩,Function.update r register (word[count]::r register)⟩ by
          simp only [eval,step,program,Fin.val_mk,dif_neg hz,Nat.add_sub_cancel]]
    exact h

theorem eval_prepend (word : List Bool) (register : Fin (K+1)) (r : RegisterFile K) :
    (program word register).eval (word.length+1) ⟨(program word register).start,r⟩=
      some ⟨0,Function.update r register (word++r register)⟩ := by
  simpa only [program,List.take_length] using eval_prefix word register word.length (by omega) r

end QuartetApprox.TreeWordConstant
