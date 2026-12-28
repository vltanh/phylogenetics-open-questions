module
public import QuartetApprox.RequestSanitizer
public import QuartetApprox.Relabeling
@[expose] public section
namespace QuartetApprox

theorem queryColor_relabel {α β} [DecidableEq α] [DecidableEq β]
    (g : α → β) (injective : Function.Injective g) (r : Request α) (x : α) :
    queryColor (mapRequest g r) (g x)=queryColor r x := by
  simp only [mapRequest,queryColor,injective.eq_iff]

theorem request_summary_relabel {α β} [DecidableEq α] [DecidableEq β]
    (g : α → β) (injective : Function.Injective g) (t : Tree α) (r : Request α) :
    summarize (queryColor (mapRequest g r)) (substitute (fun x => .tip (g x)) t)=
      summarize (queryColor r) t := by
  rw [substitution]
  apply summarize_congr_on_labels
  intro x _
  exact queryColor_relabel g injective r x

theorem tripleLoss_relabel {α β} [DecidableEq α] [DecidableEq β]
    (g : α → β) (injective : Function.Injective g) (t : Tree α) (requests : List (Request α)) :
    tripleLoss (substitute (fun x => .tip (g x)) t) (requests.map (mapRequest g))=
      tripleLoss t requests := by
  induction requests with
  | nil => simp [tripleLoss]
  | cons r rs ih =>
    have hhead : tripleLoss (substitute (fun x => .tip (g x)) t) [mapRequest g r]=tripleLoss t [r] := by
      simp only [tripleLoss_one]
      rw [request_summary_relabel g injective]
      rfl
    rw [List.map_cons,show tripleLoss (substitute (fun x => .tip (g x)) t)
        (mapRequest g r::rs.map (mapRequest g))=
      tripleLoss (substitute (fun x => .tip (g x)) t) [mapRequest g r]+
        tripleLoss (substitute (fun x => .tip (g x)) t) (rs.map (mapRequest g)) by simp [tripleLoss],hhead,ih]
    simp [tripleLoss]

theorem request_proper_relabel {α β} [DecidableEq α] [DecidableEq β]
    (g : α → β) (injective : Function.Injective g) (r : Request α)
    (proper : [r.close₁,r.close₂,r.far].Nodup) :
    [(mapRequest g r).close₁,(mapRequest g r).close₂,(mapRequest g r).far].Nodup :=
  proper.map injective

def optionCode : Option Nat → Nat
  | none => 0
  | some x => x+1

def optionDecode : Nat → Option Nat
  | 0 => none
  | x+1 => some x

@[simp] theorem optionDecode_code (x : Option Nat) : optionDecode (optionCode x)=x := by
  cases x <;> rfl

@[simp] theorem optionCode_decode (x : Nat) : optionCode (optionDecode x)=x := by
  cases x <;> rfl

theorem optionCode_injective : Function.Injective optionCode :=
  Function.LeftInverse.injective optionDecode_code

theorem optionDecode_injective : Function.Injective optionDecode :=
  Function.LeftInverse.injective optionCode_decode

theorem code_decoded_tree (t : Tree Nat) :
    substitute (fun x => .tip (optionCode x)) (substitute (fun x => .tip (optionDecode x)) t)=t := by
  rw [substitute_assoc]
  calc
    _ = substitute Tree.tip t := by
      apply substitute_congr_on_labels
      intro x _
      simp only [substitute,optionCode_decode]
    _ = _ := substitute_tip t

theorem decode_coded_tree (t : Tree (Option Nat)) :
    substitute (fun x => .tip (optionDecode x)) (substitute (fun x => .tip (optionCode x)) t)=t := by
  rw [substitute_assoc]
  calc
    _ = substitute Tree.tip t := by
      apply substitute_congr_on_labels
      intro x _
      simp only [substitute,optionDecode_code]
    _ = _ := substitute_tip t

theorem tripleLoss_option_decode (t : Tree Nat) (requests : List (Request (Option Nat))) :
    tripleLoss (substitute (fun x => .tip (optionDecode x)) t) requests=
      tripleLoss t (requests.map (mapRequest optionCode)) := by
  have h := tripleLoss_relabel optionCode optionCode_injective
    (substitute (fun x => .tip (optionDecode x)) t) requests
  rw [code_decoded_tree] at h
  exact h.symm

theorem decoded_tree_labels (t : Tree Nat) (xs : List (Option Nat))
    (valid : (labels t).Perm (xs.map optionCode)) :
    (labels (substitute (fun x => .tip (optionDecode x)) t)).Perm xs := by
  have h := valid.map optionDecode
  simpa [labels_substitute,labels,← List.map_eq_flatMap,List.map_map,Function.comp_def] using h

end QuartetApprox
