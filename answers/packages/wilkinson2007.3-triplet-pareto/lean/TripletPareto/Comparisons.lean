module

public import TripletPareto.Rows3
public import TripletPareto.Rows4
public import TripletPareto.Rows5
public import TripletPareto.Rows6a
public import TripletPareto.Rows6b
public import TripletPareto.Rows6c

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mixes6 := mixes6a ++ mixes6b ++ mixes6c

theorem proof6 : allChecked 63 mixes6 = true := by
  have p := proof6a
  have q := proof6b
  have r := proof6c
  unfold allChecked at *
  simp only [mixes6,List.all_append,p,q,r,Bool.and_true]

theorem order3 : mixes3.map Prod.fst = challengers 7 := by decide +kernel

theorem order4 : mixes4.map Prod.fst = challengers 15 := by decide +kernel

theorem order5 : mixes5.map Prod.fst = challengers 31 := by decide +kernel

theorem order6 : mixes6.map Prod.fst = challengers 63 := by decide +kernel

theorem verified_rows (M : Mask) (m : M ∈ smallMasks) :
    ∃ xs, xs.map Prod.fst = challengers M ∧ allChecked M xs = true := by
  simp [smallMasks] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨_,order3,proof3⟩
  · exact ⟨_,order4,proof4⟩
  · exact ⟨_,order5,proof5⟩
  exact ⟨_,order6,proof6⟩

theorem verified_mix (M : Mask) (m : M ∈ smallMasks) (w : Nat) (h : w ∈ challengers M) :
    ∃ L, checkedMix M w L = true := by
  obtain ⟨xs,a,b⟩ := verified_rows _ m
  rw [← a] at h
  obtain ⟨⟨x,L⟩,u,rfl⟩ := List.mem_map.mp h
  exact ⟨L,List.all_eq_true.mp b _ u⟩

end
end TripletPareto
