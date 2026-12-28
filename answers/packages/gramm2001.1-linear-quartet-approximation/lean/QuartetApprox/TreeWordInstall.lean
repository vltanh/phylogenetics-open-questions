module
public import QuartetApprox.TreeWordInstallFull
public import QuartetApprox.TreeWordInstallForkTailComplete
@[expose] public section
namespace QuartetApprox.TreeWordInstall
open Fixed TreeWordTemplate

theorem anchorAt_ofFn {b : Nat} (A : Fin b → Nat) : anchorAt (List.ofFn A)=anchorLabel A := by
  funext x
  by_cases h : x<b <;> simp [anchorAt,anchorLabel,h]

/-- The supplied local trees are serialized in the original template edge
order; runtime anchors retain their original natural labels. -/
def wire {b : Nat} (T : Tree Nat) (A : Fin b → Nat) (N : Finset Nat → Tree Nat) : List Bool :=
  Full.inputWord (List.ofFn A) (templateLocals (anchorLabel A) N T)

theorem wire_eq {b : Nat} (T : Tree Nat) (A : Fin b → Nat) (N : Finset Nat → Tree Nat) :
    wire T A N=encodeWords [encodeWords ((List.ofFn A).map TreeWordRelabel.unary),
      encodeWords ((edgeNames T).map (fun e => outputCode (N (e.image (anchorLabel A)))))] := by
  simp only [wire,Full.inputWord,templateLocals,List.map_map]
  rfl

/-- One fixed original Machine for each fixed template installs every
runtime collection of actual supplied local tree words. No solver or
execution premise is supplied by the caller. -/
theorem installer_machine (b : Nat) (T : Tree Nat) (valid : onLabels b T) :
    ∃ M : Machine,∃ C d : Nat,∀ A : Fin b → Nat,∀ N : Finset Nat → Tree Nat,
      QuartetApprox.executes M (wire T A N)
        (outputCode (install (fun e => substitute (fun x => .tip (optionDecode x)) (N e))
          (rename (anchorLabel A) T))) (C*((wire T A N).length+1)^d) := by
  obtain ⟨M,C,d,run⟩ := Full.uniform_machine FixedProgram.tail_correct T
  refine ⟨M,C,d,?_⟩
  intro A N
  have validAnchors : ∀ x∈labels T,x<(List.ofFn A).length := by
    intro x hx
    have perm : (labels T).Perm (List.range b) := valid
    have hr : x∈List.range b := perm.mem_iff.mp hx
    simpa only [List.length_ofFn,List.mem_range] using hr
  have covered : nodes T≤(templateLocals (anchorLabel A) N T).length := by rw [templateLocals_length]
  have result := run (List.ofFn A) (templateLocals (anchorLabel A) N T) validAnchors covered
  rw [anchorAt_ofFn,evaluate_original] at result
  exact result

end QuartetApprox.TreeWordInstall
