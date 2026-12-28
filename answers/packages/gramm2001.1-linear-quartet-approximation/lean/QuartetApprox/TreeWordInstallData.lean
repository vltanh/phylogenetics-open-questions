module
public import QuartetApprox.TreeWordTemplateLabels
public import QuartetApprox.RequestRelabeling
public import QuartetApprox.MinCutWordStackRead
@[expose] public section
namespace QuartetApprox.TreeWordInstall

/-- Decode each positive local label by one and substitute the supplied
lower tree at every zero marker. This is the original option decoding. -/
def plug (below : Tree Nat) : Tree Nat → Tree Nat
  | .tip 0 => below
  | .tip (x+1) => .tip x
  | .fork l r => .fork (plug below l) (plug below r)

theorem plug_decode (below t : Tree Nat) : plug below t=
    substitute (fun x : Option Nat => match x with | none => below | some y => .tip y)
      (substitute (fun y => .tip (optionDecode y)) t) := by
  induction t with
  | tip x => cases x <;> rfl
  | fork l r ihl ihr => simp only [plug,substitute,ihl,ihr]

theorem plug_tip_decode (y : Nat) (t : Tree Nat) : plug (.tip y) t=
    substitute (fun x : Option Nat => .tip (x.getD y)) (substitute (fun x => .tip (optionDecode x)) t) := by
  induction t with
  | tip x => cases x <;> rfl
  | fork l r ihl ihr => simp only [plug,substitute,ihl,ihr]

theorem install_tip (N : Finset Nat → Tree Nat) (y : Nat) :
    install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) (.tip y)=plug (.tip y) (N {y}) := by
  exact (plug_tip_decode y (N {y})).symm

theorem install_fork (N : Finset Nat → Tree Nat) (l r : Tree Nat) :
    install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) (.fork l r)=
      plug (.fork (install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) l)
        (install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) r)) (N (clade (.fork l r))) := by
  exact (plug_decode _ _).symm

theorem plug_length (below t : Tree Nat) :
    (outputCode (plug below t)).length≤(outputCode t).length*((outputCode below).length+1) := by
  induction t with
  | tip x =>
    cases x <;> simp only [plug,outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    all_goals nlinarith
  | fork l r ihl ihr =>
    simp only [plug,outputCode,List.length_cons,List.length_append]
    nlinarith

end QuartetApprox.TreeWordInstall
