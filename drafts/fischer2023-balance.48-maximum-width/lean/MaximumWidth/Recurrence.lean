module

public import MaximumWidth.General
public import MaximumWidth.Extremum
import Mathlib.Data.List.GetD

@[expose] public section
namespace MaximumWidth

theorem add_get (a b : List ℕ) (i : ℕ) :
    (addProfiles a b).getD i 0=a.getD i 0+b.getD i 0 := by
  induction a generalizing b i with
  | nil => simp [addProfiles,List.getD]
  | cons x a ih =>
    cases b with
    | nil => simp [addProfiles,List.getD]
    | cons y b =>
      cases i with
      | zero => rfl
      | succ i => exact ih b i

theorem sum_get (rows : Multiset (List ℕ)) (i : ℕ) :
    (sumProfiles rows).getD i 0=(rows.map (fun x=>x.getD i 0)).sum := by
  induction rows using Multiset.induction_on with
  | empty => simp [sumProfiles,List.getD]
  | cons x rows ih =>
    unfold sumProfiles at *
    rw [Multiset.fold_cons_left,add_get,ih,Multiset.map_cons,Multiset.sum_cons]

theorem profile_width (h : ℕ) (t : Rooted h) (d : ℕ) :
    (profile h t).getD d 0=generalWidth h t d := by
  induction h generalizing d with
  | zero => cases d <;> rfl
  | succ h ih =>
    cases t with
    | inl x => cases d <;> rfl
    | inr children =>
      cases d with
      | zero => rfl
      | succ d =>
        change (sumProfiles (children.val.map (profile h))).getD d 0 =
          (children.val.map (fun x => generalWidth h x d)).sum
        rw [sum_get,Multiset.map_map]
        congr 1
        apply Multiset.map_congr rfl
        intro x _
        exact ih x d

theorem profile_reversible (row : List ℕ) : decodeProfile (encodeProfile row)=row := by
  induction row with
  | nil => rw [encodeProfile,decodeProfile]
  | cons x xs ih => simp [encodeProfile,decodeProfile,Nat.unpair_pair,ih]

theorem general_width_above (h : ℕ) (t : Rooted h) (d : ℕ) (above : h<d) :
    generalWidth h t d=0 := by
  induction h generalizing d with
  | zero => cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ above)
    | succ d => rfl
  | succ h ih =>
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ above)
    | succ d =>
      cases t with
      | inl u => rfl
      | inr children =>
        have smaller : h<d := Nat.lt_of_succ_lt_succ above
        change (children.val.map (fun x=>generalWidth h x d)).sum=0
        have eq : (fun x : Rooted h => generalWidth h x d) = (fun _=>0) :=
          funext (fun x => ih x d smaller)
        rw [eq,sum_constants,Nat.mul_zero]

theorem general_width_le_peak (h : ℕ) (t : Rooted h) (d : ℕ) :
    generalWidth h t d≤generalPeak h t := by
  by_cases fits : d≤h
  · exact Finset.le_sup (f:=generalWidth h t) (Finset.mem_range.mpr (by omega))
  · rw [general_width_above h t d (by omega)]
    exact Nat.zero_le _

theorem get_le_profile_peak (ls : List ℕ) (i : ℕ) : ls.getD i 0≤profilePeak ls := by
  induction ls generalizing i with
  | nil => simp [profilePeak,List.getD]
  | cons x ls ih =>
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact (ih i).trans (le_max_right _ _)

theorem some_profile_peak (ls : List ℕ) :
    profilePeak ls=0 ∨ ∃ i : ℕ, ls.getD i 0=profilePeak ls := by
  induction ls with
  | nil => exact Or.inl rfl
  | cons x ls ih =>
    by_cases larger : profilePeak ls≤x
    · exact Or.inr ⟨0,(max_eq_left larger).symm⟩
    · rcases ih with z | ⟨i,hi⟩
      · omega
      · exact Or.inr ⟨i+1,hi.trans (max_eq_right (by omega)).symm⟩

theorem state_reports_width (h : ℕ) (t : Rooted h) : (state h t).1=generalPeak h t := by
  change profilePeak (profile h t)=generalPeak h t
  apply le_antisymm
  · rcases some_profile_peak (profile h t) with eq | ⟨i,q⟩
    · rw [eq]; exact Nat.zero_le _
    · rw [← q,profile_width]
      exact general_width_le_peak h t i
  · apply Finset.sup_le
    intro i _
    rw [← profile_width]
    exact get_le_profile_peak _ _

/-- Width is the first coordinate of a length-two rooted-tree recursion.
    The second is a natural code of the width profile, and the update sees
    only the multiset of child states. -/
theorem recursive_state (h : ℕ) (c : {ms : Multiset (Rooted h) // 2≤ms.card}) :
    state (h+1) (.inr c)=joinStates (c.val.map (state h)) := by
  have same : (c.val.map (state h)).map (fun s=>decodeProfile s.2) =
      c.val.map (profile h) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    exact profile_reversible (profile h x)
  unfold joinStates
  rw [same]
  rfl

theorem state_leaf (h : ℕ) :
    state (h+1) (.inl ())=(1,encodeProfile [1]) := rfl

/-- No binary two-input update using only daughter leaf counts and daughter
    maximum widths can compute maximum width. -/
theorem no_scalar_recursion :
    ¬ ∃ f : (ℕ×ℕ) → (ℕ×ℕ) → ℕ, ∀ a b : Binary,
        peak (.fork a b)=f (leaves a,peak a) (leaves b,peak b) := by
  rintro ⟨f,h⟩
  let x := Binary.leaf
  let c := Binary.fork x x
  let b := Binary.fork x c
  let a := Binary.fork c b
  let a' := Binary.fork x (Binary.fork c c)
  have same : (leaves a,peak a)=(leaves a',peak a') := by decide +kernel
  have totals : peak (.fork a b)≠peak (.fork a' b) := by decide +kernel
  apply totals
  calc
    peak (.fork a b) = f (leaves a,peak a) (leaves b,peak b) := h a b
    _ = f (leaves a',peak a') (leaves b,peak b) := congrArg (fun p => f p _) same
    _ = peak (.fork a' b) := (h a' b).symm

end MaximumWidth

namespace MaximumWidth

theorem width_recursion :
    (∀ (h : ℕ) (t : Rooted h), (state h t).1=generalPeak h t) ∧
    state 0 ()=(1,encodeProfile [1]) ∧
    (∀ h : ℕ, state (h+1) (.inl ())=(1,encodeProfile [1])) ∧
    ∀ (h : ℕ) (c : {ms : Multiset (Rooted h) // 2≤ms.card}),
      state (h+1) (.inr c)=joinStates (c.val.map (state h)) :=
  ⟨state_reports_width,rfl,state_leaf,recursive_state⟩

end MaximumWidth
