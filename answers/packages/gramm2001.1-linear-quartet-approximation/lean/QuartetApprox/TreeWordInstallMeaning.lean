module
public import QuartetApprox.TreeWordInstallLists
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Fixed
open TreeWordTemplate

def templateLocals (label : Nat → Nat) (N : Finset Nat → Tree Nat) (t : Tree Nat) : List (Tree Nat) :=
  (edgeNames t).map (fun e => N (e.image label))

theorem templateLocals_length (label : Nat → Nat) (N : Finset Nat → Tree Nat) (t : Tree Nat) :
    (templateLocals label N t).length=nodes t := by simp only [templateLocals,List.length_map,edgeNames_length]

theorem localAt_append_cons (before after : List (Tree Nat)) (t : Tree Nat) :
    localAt (before++t::after) before.length=t := by simp [localAt]

set_option maxHeartbeats 3000000 in
theorem evaluate_template (label : Nat → Nat) (N : Finset Nat → Tree Nat) (t : Tree Nat)
    (before after : List (Tree Nat)) :
    evaluate label (localAt (before++templateLocals label N t++after)) t before.length=
      install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) (rename label t) := by
  induction t generalizing before after with
  | tip x =>
    simp only [templateLocals,edgeNames,List.map_cons,List.map_nil,List.singleton_append,
      List.append_assoc,evaluate,rename_tip,install_tip,Finset.image_singleton]
    rw [localAt_append_cons]
  | fork l r ihl ihr =>
    let root := N ((clade (.fork l r)).image label)
    let ls := templateLocals label N l
    let rs := templateLocals label N r
    have all : before++templateLocals label N (.fork l r)++after=before++root::(ls++(rs++after)) := by
      simp only [templateLocals,edgeNames,List.map_cons,List.map_append,root,ls,rs,List.append_assoc,List.cons_append]
    rw [all,evaluate]
    have leftInput : (before++[root])++templateLocals label N l++(rs++after)=before++root::(ls++(rs++after)) := by
      simp only [ls,List.append_assoc,List.cons_append,List.nil_append]
    have left := ihl (before++[root]) (rs++after)
    rw [leftInput] at left
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero] at left
    have rightInput : (before++root::ls)++templateLocals label N r++after=before++root::(ls++(rs++after)) := by
      simp only [rs,List.append_assoc,List.cons_append]
    have right := ihr (before++root::ls) after
    rw [rightInput] at right
    have rightIndex : (before++root::ls).length=before.length+1+nodes l := by
      simp only [List.length_append,List.length_cons,ls,templateLocals_length]
      omega
    rw [rightIndex] at right
    rw [left,right,localAt_append_cons]
    simp only [rename_fork,install_fork]
    have he : root=N (clade (.fork (rename label l) (rename label r))) :=
      congrArg N (clade_rename label (.fork l r)).symm
    rw [he]

theorem evaluate_original (label : Nat → Nat) (N : Finset Nat → Tree Nat) (t : Tree Nat) :
    evaluate label (localAt (templateLocals label N t)) t 0=
      install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) (rename label t) := by
  simpa only [List.nil_append,List.append_nil,List.length_nil] using evaluate_template label N t [] []

end QuartetApprox.TreeWordInstall.Fixed
