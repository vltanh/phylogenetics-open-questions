module

public import FoldingGap.Alternatives

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure

private def cluster (y x p q : Bool) : WidePt → Prop :=
  fun v => (![false,false,!y,x,y,p,q,x,!y,p,q,y] : WidePt → Bool) v

private def wide_start (y : Bool) : WidePt := if y then 4 else 2

private theorem wide_side (y x p q : Bool) (legal : y = true → x = false) :
    Side wide (wide_start y) (cluster y x p q) := by
  constructor
  · simp [cluster,wide]
  · cases y <;> rfl
  · have table : ∀ y x p q : Bool, (y = true → x = false) →
        ∀ v, v ≠ wide.root → v ≠ wide_start y →
          ∃ u, Arc wide u v ∧ (cluster y x p q u ↔ cluster y x p q v) := by
      unfold Arc cluster
      decide
    exact table y x p q legal

private def hit (a b l : Tax) : Bool := decide (a = l ∨ b = l)

private def right (a b c : Tax) : Bool := hit a b 4 || decide (c = 1)

theorem wide_display : Covers input wide := by
  intro a b c h
  let y := right a b c
  let x := hit a b 0
  let p := hit a b 2
  let q := hit a b 3
  have pattern (a b c : Tax) (h : input.informative a b c) :
      (right a b c = true → hit a b 0 = false) ∧
      cluster (right a b c) (hit a b 0) (hit a b 2) (hit a b 3) (wide.leaf a) ∧
      cluster (right a b c) (hit a b 0) (hit a b 2) (hit a b 3) (wide.leaf b) ∧
      ¬cluster (right a b c) (hit a b 0) (hit a b 2) (hit a b 3) (wide.leaf c) := by
    revert h
    simp only [Gene.informative, Three, input, cluster]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact ⟨h.1,_,_,wide_side y x p q (pattern a b c h).1,(pattern a b c h).2⟩

private def subset (f : Tax → Bool) : ThinPt → Prop :=
  fun v => (![false,false,false,false,true,f 0,f 1,f 2,f 3,f 4,f 0,f 1,f 2,f 3,f 4] : ThinPt → Bool) v

private theorem thin_side (f : Tax → Bool) : Side thin 4 (subset f) := by
  constructor
  · simp [thin,subset]
  · simp [subset]
  · intro v n h
    have table : ∀ a b c d e : Bool, ∀ v, v ≠ thin.root → v ≠ 4 →
        ∃ u, Arc thin u v ∧ (subset ![a,b,c,d,e] u ↔ subset ![a,b,c,d,e] v) := by
      unfold Arc subset
      decide
    have eq : f = ![f 0,f 1,f 2,f 3,f 4] := by funext i; fin_cases i <;> rfl
    rw [eq]
    exact table _ _ _ _ _ v n h

theorem thin_display (a b c : Tax) (h : Three a b c) : Shows thin a b c := by
  have read (f : Tax → Bool) (x : Tax) : subset f (thin.leaf x) ↔ f x = true := by
    fin_cases x <;> rfl
  refine ⟨h,_,_,thin_side (hit a b),?_⟩
  rw [read,read,read]
  simp [hit,h.2.1,h.2.2]

end Figure

end FoldingGap
