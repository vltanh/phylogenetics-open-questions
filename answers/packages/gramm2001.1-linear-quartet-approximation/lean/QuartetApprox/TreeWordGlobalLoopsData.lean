module
public import QuartetApprox.TreeWordGlobalLayout
@[expose] public section
namespace QuartetApprox.TreeWordGlobal.Loops
open WordProgram TreeWordEnumerate

def phase (b R : Nat) (p : Fin 3) (i : Fin (width b R)) : Fin (registers b R+1) :=
  ⟨![56+i.val,57+width b R+i.val,57+2*width b R+i.val] p,
    by have hi := i.isLt; fin_cases p <;> simp [registers] <;> omega⟩

def coordinate (b R r : Nat) (hr : r≤R) (i : Fin (b+2*r)) : Fin (width b R) :=
  ⟨if i.val<b+r then i.val else b+R+(i.val-(b+r)),by
    have hi := i.isLt
    unfold width
    split_ifs <;> omega⟩

def layer (b R r : Nat) (hr : r≤R) (i : Fin (b+2*r)) : Layer (registers b R) :=
  { bound := if i.val<b+r then loop b R 0 else edgeBound b R
    index := phase b R 0 (coordinate b R r hr i)
    counter := phase b R 1 (coordinate b R r hr i)
    temp := phase b R 2 (coordinate b R r hr i) }

def layers (b R r : Nat) (hr : r≤R) := List.ofFn (layer b R r hr)
def bounds (b r n E : Nat) := List.ofFn (fun i : Fin (b+2*r) => if i.val<b+r then n else E)

def bodyWrites (b R : Nat) : Finset (Fin (registers b R+1)) :=
  Finset.univ.filter (fun j => j.val<44 ∨ j.val=46 ∨ j.val=47 ∨ j.val=48 ∨
    j.val=51 ∨ j.val=52 ∨ j.val=53 ∨ j.val=54 ∨ j.val=55)

theorem coordinate_injective (b R r : Nat) (hr : r≤R) :
    Function.Injective (coordinate b R r hr) := by
  intro i j he
  have hv := congrArg Fin.val he
  apply Fin.ext
  dsimp [coordinate] at hv
  have hi := i.isLt
  have hj := j.isLt
  split_ifs at hv <;> omega

theorem phase_eq (b R : Nat) (p q : Fin 3) (i j : Fin (width b R))
    (he : phase b R p i=phase b R q j) : p=q ∧ i=j := by
  have hv := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  fin_cases p <;> fin_cases q <;> simp [phase] at hv <;>
    first | exact ⟨rfl,Fin.ext (by omega)⟩ | omega

theorem phase_ge56 (b R : Nat) (p : Fin 3) (i : Fin (width b R)) :
    56≤(phase b R p i).val := by
  fin_cases p <;> simp [phase] <;> omega

theorem phase_not_edge (b R : Nat) (p : Fin 3) (i : Fin (width b R)) :
    phase b R p i≠edgeBound b R := by
  intro he
  have hv := congrArg Fin.val he
  have hi := i.isLt
  fin_cases p <;> simp [phase,edgeBound] at hv <;> omega

theorem phase_not_writes (b R : Nat) (p : Fin 3) (i : Fin (width b R)) :
    phase b R p i∉bodyWrites b R := by
  have h := phase_ge56 b R p i
  simp only [bodyWrites,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem mem_work (ls : List (Layer K)) (j : Fin (K+1)) :
    j∈workRegisters ls ↔ ∃ l∈ls,j=l.index ∨ j=l.counter ∨ j=l.temp := by
  induction ls with
  | nil => simp [workRegisters]
  | cons l ls ih =>
    simp only [workRegisters,List.mem_cons,ih]
    constructor
    · rintro (h|h|h|⟨a,ha,h⟩)
      · exact ⟨l,Or.inl rfl,Or.inl h⟩
      · exact ⟨l,Or.inl rfl,Or.inr (Or.inl h)⟩
      · exact ⟨l,Or.inl rfl,Or.inr (Or.inr h)⟩
      · exact ⟨a,Or.inr ha,h⟩
    · rintro ⟨a,(rfl|ha),h⟩
      · rcases h with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨a,ha,h⟩))

theorem phase_list_nodup (b R : Nat) (ids : List (Fin (width b R))) (hi : ids.Nodup) :
    (ids.flatMap (fun i => [phase b R 0 i,phase b R 1 i,phase b R 2 i])).Nodup := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨hne,htail⟩ := List.nodup_cons.mp hi
    have tail := ih htail
    have sep (p : Fin 3) : phase b R p i∉ids.flatMap (fun j => [phase b R 0 j,phase b R 1 j,phase b R 2 j]) := by
      intro h
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h
      all_goals exact hne ((phase_eq b R _ _ _ _ h).2 ▸ hj)
    have distinct (p q : Fin 3) (hpq : p≠q) : phase b R p i≠phase b R q i :=
      fun h => hpq (phase_eq b R _ _ _ _ h).1
    simpa only [List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] using
      And.intro (And.intro (distinct 0 1 (by decide)) (And.intro (distinct 0 2 (by decide)) (sep 0)))
        (And.intro (And.intro (distinct 1 2 (by decide)) (sep 1)) (And.intro (sep 2) tail))

theorem work_nodup (b R r : Nat) (hr : r≤R) : (workRegisters (layers b R r hr)).Nodup := by
  have hi : (List.ofFn (coordinate b R r hr)).Nodup := List.nodup_ofFn.mpr (coordinate_injective b R r hr)
  have h := phase_list_nodup b R (List.ofFn (coordinate b R r hr)) hi
  have general (ls : List (Layer (registers b R))) : workRegisters ls=ls.flatMap (fun l => [l.index,l.counter,l.temp]) := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [workRegisters,ih]
  rw [general]
  simpa only [layers,List.ofFn_eq_map,List.flatMap_map,Function.comp_def,layer] using h

end QuartetApprox.TreeWordGlobal.Loops
