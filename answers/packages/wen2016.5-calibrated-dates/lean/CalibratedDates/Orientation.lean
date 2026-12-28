module

public import CalibratedDates.Signal

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory Real

variable {p : Gall} {x y : Network} {K : Set Network}

theorem hybrid_label (h : legal x) {i : Fin 3} (hi : i ≠ x.1) :
    signature x (some ((x.1,false),false)) < signature x (some ((i,false),false)) := by
  have hb := basal_minimal h
  change moment (decode x.2) (role x.1 x.1) 1 < moment (decode x.2) (role x.1 i) 1
  rw [role, ite_eq_left rfl,role, ite_eq_right hi]
  split
  · exact hb.1
  · exact hb.2

private theorem indexed (h : Fin 3) (j : Pair) :
    ∃ i : PairIndex, ∀ t, marginal (h,t) i = pairLaw (decode t) j := by
  cases j with
  | parents =>
    exact ⟨(h,false),fun t => by simp [marginal,role]⟩
  | first =>
    have hf : h+1 ≠ h := by fin_cases h <;> decide
    exact ⟨(h+1,false),fun t => by simp [marginal,role,hf]⟩
  | second =>
    have hf : h+2 ≠ h := by fin_cases h <;> decide
    have hg : h+2 ≠ h+1 := by fin_cases h <;> decide
    exact ⟨(h+2,false),fun t => by simp [marginal,role,hf,hg]⟩
  | both =>
    exact ⟨(h,true),fun t => by simp [marginal]⟩

theorem network_unique (hx : legal x) (hy : legal y) (he : signature x = signature y) : x = y := by
  have hh : x.1 = y.1 := by
    by_contra hn
    have ha := hybrid_label hx (Ne.symm hn)
    rw [he] at ha
    exact (hybrid_label hy hn).not_ge ha.le
  obtain ⟨h,u⟩ := x
  obtain ⟨k,v⟩ := y
  change h = k at hh
  subst k
  have ha : agrees (decode u) (decode v) := by
    intro j s hs
    obtain ⟨i,hi⟩ := indexed h j
    obtain ⟨b,hb⟩ : ∃ b : Bool, s = order b := by
      rcases mem_insert.mp hs with rfl | e
      · exact ⟨false,rfl⟩
      · exact ⟨true,mem_singleton.mp e⟩
    rw [hb,moment,moment,← hi,← hi]
    exact congrFun he (some (i,b))
  have hv := gall_unique hx hy ha
  change decode u = decode v at hv
  simp only [decode,Gall.mk.injEq] at hv
  have huv : u = v := by
    funext i
    fin_cases i <;> simp_all
  exact congrArg (h, ·) huv

end CalibratedDates
