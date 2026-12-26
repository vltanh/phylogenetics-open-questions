module
public import DriftDistance.Defs
@[expose] public noncomputable section
namespace DriftDistance
open Finset

def entry (s : I → ℚ) (W C : Finset I) (hit : Bool) : ℚ :=
  if hit then (∑ i,s i)*((C∩W).card:ℚ)/(3*C.card) else (∑ i∈C,s i)/(3*C.card)

def contrast {N : ℕ} (r : Count N) (W : Obs (Count N) → Finset I) (hit : Bool)
    (v : Obs (Count N)) : ℚ :=
  if chordOut v = kurOut v then 0 else
    entry (Pr r 2 1 v) (W v) (chordOut v) hit -
    entry (Pr r 2 1 v) (W v) (kurOut v) hit

def contrastSum {N : ℕ} (r : Count N) (W : Obs (Count N) → Finset I) (hit : Bool) :=
  ∑ x,∑ y,∑ z,contrast r W hit ⟨x,y,z⟩

theorem contrast_eq {N : ℕ} (r : Count N) (W : Obs (Count N) → Finset I) (hit : Bool) :
    contrastSum r W hit =
    if hit then agreement r 2 1 chordOut W - agreement r 2 1 kurOut W
    else success r 2 1 chordOut - success r 2 1 kurOut := by
  cases hit <;> simp only [contrastSum,agreement,success,←sum_sub_distrib,Bool.false_eq_true,
    ↓reduceIte] <;> refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  all_goals
    unfold contrast
    split
    · rename_i he
      simp [he]
    · rfl

set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

theorem check_0 :
    contrastSum (0:Count 6) (fun v => best (Pr 0 2 1 v)) false = fourGap 0 false ∧
    contrastSum (0:Count 6) (fun v => best (Pr 0 2 1 v)) true = fourGap 0 true := by
  decide +kernel

theorem check_1 :
    contrastSum (1:Count 6) (fun v => best (Pr 1 2 1 v)) false = fourGap 1 false ∧
    contrastSum (1:Count 6) (fun v => best (Pr 1 2 1 v)) true = fourGap 1 true := by
  decide +kernel

theorem check_2 :
    contrastSum (2:Count 6) (fun v => best (Pr 2 2 1 v)) false = fourGap 2 false ∧
    contrastSum (2:Count 6) (fun v => best (Pr 2 2 1 v)) true = fourGap 2 true := by
  decide +kernel

theorem check_3 :
    contrastSum (3:Count 6) (fun v => best (Pr 3 2 1 v)) false = fourGap 3 false ∧
    contrastSum (3:Count 6) (fun v => best (Pr 3 2 1 v)) true = fourGap 3 true := by
  decide +kernel

theorem check_4 :
    contrastSum (4:Count 6) (fun v => best (Pr 4 2 1 v)) false = fourGap 4 false ∧
    contrastSum (4:Count 6) (fun v => best (Pr 4 2 1 v)) true = fourGap 4 true := by
  decide +kernel

theorem check_5 :
    contrastSum (5:Count 6) (fun v => best (Pr 5 2 1 v)) false = fourGap 5 false ∧
    contrastSum (5:Count 6) (fun v => best (Pr 5 2 1 v)) true = fourGap 5 true := by
  decide +kernel

theorem check_6 :
    contrastSum (6:Count 6) (fun v => best (Pr 6 2 1 v)) false = fourGap 6 false ∧
    contrastSum (6:Count 6) (fun v => best (Pr 6 2 1 v)) true = fourGap 6 true := by
  decide +kernel

end DriftDistance
