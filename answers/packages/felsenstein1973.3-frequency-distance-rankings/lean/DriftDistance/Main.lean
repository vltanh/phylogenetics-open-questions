module
public import DriftDistance.Metric
public import DriftDistance.Radical
public import DriftDistance.Profile
public import DriftDistance.Slices
public import DriftDistance.Six
public import DriftDistance.Policy
public noncomputable section
namespace DriftDistance
open Finset

theorem true_total (r : Count 14) (v : Obs (Count 14)) :
    ∑ i,Pr r 2 1 v i = ((∑ i,numPr r 2 1 v i):ℕ)/(unitD 14:ℚ)^5 := by
  simp only [rationalPr r 2 1 v _ (by decide),←sum_div,Nat.cast_sum]

theorem score_div (s d a b c f : ℚ) :
    s/d*a/(3*b) - s/d*c/(3*f) = (s*a/(3*b)-s*c/(3*f))/d := by
  simp only [div_eq_mul_inv]
  ring

theorem contribution_eq (v : Obs (Count 14)) (r : Count 14) :
    contrast r (fun u => best (profiled u)) true v =
      contribution v r / (unitD 14:ℚ)^5 := by
  unfold contribution contrast
  dsimp only
  split
  · rw [zero_div]
  simp only [entry,↓reduceIte,true_total,profile_best]
  exact score_div _ _ _ _ _ _

theorem sum_eq (r : Count 14) :
    contrastSum r (fun u => best (profiled u)) true =
      (∑ x,slab x r)/(unitD 14:ℚ)^5 := by
  simp only [contrastSum,contribution_eq,slab,←sum_div]

theorem same_count_obstruction :
    let v : Obs (Count 6) := ⟨1,2,2⟩
    Pr (3 : Count 6) 2 1 v 1/Pr (3 : Count 6) 2 1 v 0=(17759683/17008750:ℚ) ∧
    Pr (3 : Count 6) 2 1 v 0<Pr (3 : Count 6) 2 1 v 1 ∧
    Pr (3 : Count 6) 2 1 v 1=Pr (3 : Count 6) 2 1 v 2 := by
  decide +kernel

theorem four_reduction (r : Count 6) :
    (success r 2 1 chordOut-success r 2 1 kurOut=fourGap r false) ∧
    (let W := fun v => best (Pr r 2 1 v)
     agreement r 2 1 chordOut W-agreement r 2 1 kurOut W=fourGap r true) := by
  let W := fun v => best (Pr r 2 1 v)
  have h : contrastSum r W false=fourGap r false ∧ contrastSum r W true=fourGap r true := by
    unfold W
    fin_cases r
    · exact check_0
    · exact check_1
    · exact check_2
    · exact check_3
    · exact check_4
    · exact check_5
    · exact check_6
  rw [contrast_eq,contrast_eq] at h
  exact h

theorem success_reversal :
    success (1 : Count 6) 2 1 chordOut-success (1 : Count 6) 2 1 kurOut=
      (11803308490625/914039610015744:ℚ) ∧
    success (3 : Count 6) 2 1 chordOut-success (3 : Count 6) 2 1 kurOut=
      (-181984975/15479341056:ℚ) := by
  rw [(four_reduction 1).1,(four_reduction 3).1]
  decide +kernel

theorem agreement_reversal :
    let W := fun (r : Count 6) v => best (Pr r 2 1 v)
    agreement (1 : Count 6) 2 1 chordOut (W 1)-agreement (1 : Count 6) 2 1 kurOut (W 1)=
      (20151572040625/514147280633856:ℚ) ∧
    agreement (3 : Count 6) 2 1 chordOut (W 3)-agreement (3 : Count 6) 2 1 kurOut (W 3)=
      (-6167305925/156728328192:ℚ) := by
  dsimp only
  rw [(four_reduction 1).2,(four_reduction 3).2]
  decide +kernel

theorem profile_total (r : Count 14) (t : Count 14 → ℚ)
    (agree : ∀ x,slab x r = t x) :
    agreement r 2 1 chordOut (fun v => best (profiled v)) -
    agreement r 2 1 kurOut (fun v => best (profiled v)) =
    (∑ x,t x)/(unitD 14:ℚ)^5 := by
  have h := sum_eq r
  rw [contrast_eq] at h
  exact h.trans (congrArg (fun s : ℚ => s/(unitD 14:ℚ)^5)
    (sum_congr rfl (fun x _ => agree x)))

theorem transfer_bounds (g : Count 14 → ℚ)
    (e : ∀ r (t : Count 14 → ℚ), (∀ x,slab x r = t x) → g r = (∑ x,t x)/(unitD 14:ℚ)^5) :
    (37113/1000000:ℚ)<g 1 ∧ g 1<37114/1000000 ∧
    (-1611/1000000:ℚ)<g 7 ∧ g 7< -1610/1000000 := by
  rw [e 1 totals_1 slabs_1,e 7 totals_7 slabs_7]
  decide +kernel

theorem profiled_reversal :
    let gap := fun r : Count 14 =>
      agreement r 2 1 chordOut (fun v => best (profiled v))-
      agreement r 2 1 kurOut (fun v => best (profiled v))
    (37113/1000000:ℚ)<gap 1 ∧ gap 1<37114/1000000 ∧
    (-1611/1000000:ℚ)<gap 7 ∧ gap 7< -1610/1000000 := by
  exact transfer_bounds (fun r =>
    agreement r 2 1 chordOut (fun v => best (profiled v)) -
    agreement r 2 1 kurOut (fun v => best (profiled v))) profile_total
end DriftDistance
