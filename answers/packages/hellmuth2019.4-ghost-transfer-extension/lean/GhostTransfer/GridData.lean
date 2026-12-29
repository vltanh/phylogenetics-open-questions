module

public import GhostTransfer.Common

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset


namespace Grid

variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Species (K : Type) := Bool × Bool × K

inductive Gene (K : Type) where
  | origin
  | pair (b : Bool) (i j : K)
  | copy (b side : Bool) (i j : K)
  deriving Fintype, DecidableEq

open Gene

def parent : Gene K → Gene K
  | .origin | .pair .. => .origin
  | .copy b false i j => .pair b i j
  | .copy b true i j => .pair b j i

def label (z : K) : Gene K → Species K
  | .copy b side i _ => (b,side,i)
  | _ => (false,false,z)

def kind : Gene K → Event
  | .origin => .transfer
  | .pair .. => .speciation
  | .copy .. => .leaf

def crossed : Gene K → Bool
  | .pair b _ _ => b
  | _ => false

def level : Gene K → ℕ
  | .origin => 0
  | .pair .. => 1
  | .copy .. => 2

def family (z : K) : Input (Gene K) (Species K) where
  root := .origin
  parent := parent
  depth := level
  height v := 2 - level v
  event := kind
  crossed := crossed
  species := label z
  root_parent := rfl
  root_depth := rfl
  root_internal := by simp [kind]
  root_vertical := rfl
  parent_depth := by
    rintro (_|⟨b,i,j⟩|⟨b,side,i,j⟩) ne
    · contradiction
    · simp [parent,level]
    · cases side <;> simp [level,parent]
  child_height := by
    rintro (_|⟨b,i,j⟩|⟨b,side,i,j⟩) ne
    · contradiction
    · simp [parent,level]
    · cases side <;> simp [level,parent]
  leaf_iff := by
    intro v
    cases v with
    | origin =>
      exact ⟨by simp [kind],fun h => (h (.pair false z z) (by simp) rfl).elim⟩
    | pair b i j =>
      exact ⟨by simp [kind],fun h => (h (.copy b false i j) (by simp) rfl).elim⟩
    | copy b side i j =>
      refine ⟨?_,fun _ => rfl⟩
      rintro _ (_|⟨c,l,m⟩|⟨c,d,l,m⟩) _
      · simp [parent]
      · simp [parent]
      · cases d <;> simp [parent]
  branching := by
    intro u nu
    apply one_lt_card.mpr
    cases u with
    | origin =>
      exact ⟨.pair false z z,mem_filter.mpr ⟨mem_univ _,by simp,rfl⟩,.pair true z z,mem_filter.mpr ⟨mem_univ _,by simp,rfl⟩,by simp⟩
    | pair b i j =>
      exact ⟨.copy b false i j,mem_filter.mpr ⟨mem_univ _,by simp,rfl⟩,.copy b true j i,mem_filter.mpr ⟨mem_univ _,by simp,rfl⟩,by simp⟩
    | copy => exact (nu rfl).elim
  vertical_child := by
    intro u nu
    cases u with
    | origin => exact ⟨.pair false z z,by simp,rfl,rfl⟩
    | pair b i j => exact ⟨.copy b false i j,by simp,rfl,rfl⟩
    | copy => exact (nu rfl).elim
  transfer_child := by
    intro u hu
    cases u with
    | origin => exact ⟨.pair true z z,by simp,rfl,rfl⟩
    | pair | copy => simp [kind] at hu
  transfer_source := by
    intro v e
    cases v <;> simp_all [parent,crossed,kind]
  species_surjective := by
    rintro ⟨b,c,i⟩
    exact ⟨.copy b c i z,rfl,rfl⟩

def atPair (s : Species K) (j : K) : Gene K :=
  if s.2.1 then .pair s.1 j s.2.2 else .pair s.1 s.2.2 j

end Grid

end
end GhostTransfer
