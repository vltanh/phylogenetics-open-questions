module
public import LocationMetric.Minimum
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

open Join

theorem charged_metric (d : Prices α) (f s : Spacing) (price : PriceMetric d)
    (mon : Monotone f) (m : Monotone s) (lower : f ≤ s)
    (hs : ∀ j, s j ≤ s 0 + f j) (safe : Safe d f s) :
    IsFiniteMetric (chargedDistance d f s) := by
  have reverseCost (A : List (Column α)) (g : Spacing) (k : ℕ) :
      staged d f g k (A.map Prod.swap) = staged d f g k A := by
    induction A generalizing g k with
    | nil => rfl
    | cons p A ih =>
      obtain ⟨a,b⟩ := p
      by_cases eq : a = b
      · subst b
        simp [staged,ih]
      · simp [staged,ih,eq,Ne.symm eq,price.2.1 b a]
  have reverse (x y : List α) : chargedDistance d f s y x ≤ chargedDistance d f s x y := by
    obtain ⟨A,⟨rfl,rfl,valid⟩,h⟩ := attain d f s x y
    rw [h]
    refine sInf_le ⟨A.map Prod.swap,⟨?_,?_,?_⟩,by rw [reverseCost]⟩
    · simp [List.filterMap_map]
    · simp [List.filterMap_map]
    · intro p mem
      obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp mem
      exact fun e => valid _ h (congrArg Prod.swap e)
  have zero (A : List (Column α)) (g : Spacing) (k : ℕ)
      (z : staged d f g k A = 0) : A.filterMap Prod.fst = A.filterMap Prod.snd := by
    induction A generalizing g k with
    | nil => rfl
    | cons p A ih =>
      obtain ⟨a,b⟩ := p
      rw [staged] at z
      split at z
      next e => subst b; simp [List.filterMap_cons,ih _ _ z]
      next ne =>
        have hz : d a b ≤ 0 := (le_add_right (le_add_right le_rfl)).trans z.le
        exact (ne ((price.1 a b).mp (nonpos_iff_eq_zero.mp hz))).elim
  have diag (x : List α) (k : ℕ) : ∃ A, IsAlignment x x A ∧ staged d f s k A = 0 := by
    induction x generalizing k with
    | nil => exact ⟨[],by simp [IsAlignment],rfl⟩
    | cons a x ih =>
      obtain ⟨A,ok,hit⟩ := ih (k+1)
      exact ⟨_,cons_ok ok (some a) (some a) (by simp),by simpa [staged] using hit⟩
  refine ⟨?_,?_,fun x y => le_antisymm (reverse y x) (reverse x y),?_⟩
  · intro x y
    obtain ⟨A,_,h⟩ := attain d f s x y
    rw [h]
    exact ENNReal.coe_ne_top
  · intro x y
    constructor
    · intro h
      obtain ⟨A,⟨rfl,rfl,_⟩,hit⟩ := attain d f s x y
      exact zero A s 0 (ENNReal.coe_eq_zero.mp (hit.symm.trans h))
    · rintro rfl
      obtain ⟨A,ok,hit⟩ := diag x 0
      exact nonpos_iff_eq_zero.mp (sInf_le ⟨A,ok,by simp [hit]⟩)
  · intro x y z
    obtain ⟨A,⟨ax,ay,aa⟩,ha⟩ := attain d f s x y
    obtain ⟨B,⟨by',bz,bb⟩,hb⟩ := attain d f s y z
    have gl := glue A B aa bb (ay.trans by'.symm)
    obtain ⟨C,valid,hc⟩ := (compose price mon gl s lower m hs safe 0).done
    rw [ax,bz] at valid
    rw [ha,hb,← ENNReal.coe_add]
    exact le_trans (sInf_le ⟨C,valid,rfl⟩) (ENNReal.coe_le_coe.mpr hc)

theorem staged_same (d : Prices α) (f : Spacing) (k : ℕ) (A : List (Column α)) :
    staged d f f k A = costFrom d f k A := by
  induction A generalizing k with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    simp [staged,costFrom,ih]

theorem spacing_metric (prices : Prices α) (spacing : Spacing)
    (hprice : PriceMetric prices) (hmono : Monotone spacing)
    (hcancel : ShiftedSubadditive spacing ∨ UniformIndels prices) :
    IsFiniteMetric (distance prices spacing) := by
  have hm := charged_metric prices spacing spacing hprice hmono hmono le_rfl
    (fun _ => le_add_left le_rfl) (hcancel.imp_left (fun h => ⟨rfl,h⟩))
  have eq : chargedDistance prices spacing spacing = distance prices spacing := by
    funext x y
    simp only [chargedDistance,staged_same,distance,cost]
  exact eq ▸ hm

end LocationMetric
