module

public import OPR.ApproxDefs

@[expose] public section

namespace OPR

variable {α : Type} [DecidableEq α]

def pin (fixed : List α) (σ ρ : α → Mode) : α → Mode :=
  fun v => if v ∈ fixed then σ v else ρ v

def freeActive (vars fixed : List α) (χ : BinaryCharacter α) : List α :=
  (activeVars vars χ).filter (fun v => decide (v ∉ fixed))

def covers (vars fixed : List α) (cs : List (BinaryCharacter α)) : Prop :=
  ∀ χ ∈ cs, (freeActive vars fixed χ).length ≤ 1

def conditionedRow (vars fixed : List α) (σ : α → Mode)
    (χ : BinaryCharacter α) : CharacterRow α :=
  let score := fun m => siteScore vars χ (pin fixed σ (fun _ => m))
  ⟨(freeActive vars fixed χ).head?, modeTable (score .positive) (score .negative) (score .neutral)⟩

def conditioned (vars fixed : List α) (cs : List (BinaryCharacter α)) (σ : α → Mode) :
    α → Mode :=
  pin fixed σ (optimizeRows (cs.map (conditionedRow vars fixed σ)))

def searchModes (f : (α → Mode) → Nat) : List α → (α → Mode) → (α → Mode) × Nat
  | [], σ => (σ, f σ)
  | v :: vs, σ =>
      let pos := searchModes f vs (fun w => if w = v then .positive else σ w)
      let neg := searchModes f vs (fun w => if w = v then .negative else σ w)
      let neu := searchModes f vs (fun w => if w = v then .neutral else σ w)
      let choose := fun m => match m with
        | Mode.positive => pos
        | Mode.negative => neg
        | Mode.neutral => neu
      choose (bestMode (fun m => (choose m).2))

def optimizeCover (vars fixed : List α) (cs : List (BinaryCharacter α)) : α → Mode :=
  let extend := conditioned vars fixed cs
  let f := fun σ => binaryProfileScore cs (tree vars (extend σ))
  extend (searchModes f fixed (fun _ => .neutral)).1

def approximate (vars : List α) (cs : List (BinaryCharacter α)) (r q : Nat) : α → Mode :=
  if (2 * q + 1) * r ≤ 2 * vars.length + 1 then fun _ => .neutral
  else optimizeCover vars vars cs

end OPR
