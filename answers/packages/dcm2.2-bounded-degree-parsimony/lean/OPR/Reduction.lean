import OPR.Defs

namespace OPR

/-- The entire comb has a two-state optimal root set exactly when a literal is satisfied. -/
theorem comb_fitch (vars : List α) (c : Clause α) (ρ : α → Mode) :
    fitch (BTree.map (character c) (comb vars ρ)) =
      (baseCost vars c, if satisfies vars c ρ then State.both else State.one) := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    change fitch (BTree.map (character c)
        (resolve (ρ v) (cherry v false) (cherry v true) (comb vs ρ))) =
      ((if (c v).isSome then 1 else 2) + baseCost vs c,
        if ((match c v with | none => false | some p => modeMatches (ρ v) p) ||
          satisfies vs c ρ) then State.both else State.one)
    cases hm : ρ v <;> cases hp : c v with
    | none =>
      cases hs : satisfies vs c ρ <;>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at ih <;>
        simp [resolve, BTree.map, cherry, character, fitch, combine, ih,
          hp] <;> omega
    | some p =>
      cases p <;> cases hs : satisfies vs c ρ <;>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at ih <;>
        simp [resolve, BTree.map, cherry, character, fitch, combine, ih,
          modeMatches, hp] <;> omega

/-- Exact, uniform score identity for the constructed binary tree and one character. -/
theorem tree_fitch_score (vars : List α) (c : Clause α) (ρ : α → Mode) :
    (fitch (BTree.map (character c) (tree vars ρ))).1 =
      baseCost vars c + if satisfies vars c ρ then 0 else 1 := by
  simp only [tree, BTree.map, fitch, character, Bool.false_eq_true, ↓reduceIte]
  rw [comb_fitch]
  cases hs : satisfies vars c ρ <;> simp [combine]

/-- A Boolean assignment is embedded without using the neutral resolution. -/
def booleanModes (a : α → Bool) : α → Mode :=
  fun v => if a v then .positive else .negative

/-- A genuine truth assignment completes every neutral resolution as false. -/
def complete (ρ : α → Mode) : α → Bool :=
  fun v => match ρ v with
    | .positive => true
    | _ => false

def clauseTrue (vars : List α) (c : Clause α) (a : α → Bool) : Bool :=
  vars.any (fun v => match c v with
    | none => false
    | some p => a v == p)

theorem boolean_satisfies (vars : List α) (c : Clause α) (a : α → Bool) :
    satisfies vars c (booleanModes a) = clauseTrue vars c a := by
  simp only [satisfies, clauseTrue]
  congr 1
  funext v
  cases hp : c v with
  | none => rfl
  | some p =>
    cases p <;> cases ha : a v <;> simp [booleanModes, modeMatches, ha]

/-- Neutral resolutions never help: completion preserves every satisfied clause. -/
theorem complete_preserves (vars : List α) (c : Clause α) (ρ : α → Mode)
    (h : satisfies vars c ρ = true) :
    clauseTrue vars c (complete ρ) = true := by
  simp only [satisfies, List.any_eq_true] at h
  obtain ⟨v, hv, hm⟩ := h
  simp only [clauseTrue, List.any_eq_true]
  refine ⟨v, hv, ?_⟩
  cases hp : c v with
  | none => simp [hp] at hm
  | some p =>
    cases hr : ρ v <;> cases p <;> simp [hp, hr, modeMatches, complete] at hm ⊢

/-- Clause multisets, including repeated characters, are allowed. -/
def profileScore (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) : Nat :=
  (cs.map (fun c => (fitch (BTree.map (character c) (tree vars ρ))).1)).sum

def profileBase (vars : List α) (cs : List (Clause α)) : Nat :=
  (cs.map (baseCost vars)).sum

def unsatisfied (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) : Nat :=
  (cs.map (fun c => if satisfies vars c ρ then 0 else 1)).sum

theorem profile_score (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) :
    profileScore vars cs ρ = profileBase vars cs + unsatisfied vars cs ρ := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [profileScore, profileBase, unsatisfied, List.map_cons, List.sum_cons]
    rw [tree_fitch_score]
    simpa only [profileScore, profileBase, unsatisfied, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using congrArg (fun n => baseCost vars c +
        (if satisfies vars c ρ then 0 else 1) + n) ih

theorem unsatisfied_eq_zero_iff (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) :
    unsatisfied vars cs ρ = 0 ↔ ∀ c ∈ cs, satisfies vars c ρ = true := by
  induction cs with
  | nil => simp [unsatisfied]
  | cons c cs ih =>
    change (if satisfies vars c ρ then 0 else 1) + unsatisfied vars cs ρ = 0 ↔ _
    rw [Nat.add_eq_zero_iff, ih]
    cases hs : satisfies vars c ρ <;> simp [hs]

/-- Decision reduction: the baseline is attainable exactly for satisfiable formulae. -/
theorem satisfiable_iff_baseline (vars : List α) (cs : List (Clause α)) :
    (∃ a : α → Bool, ∀ c ∈ cs, clauseTrue vars c a = true) ↔
    (∃ ρ : α → Mode, profileScore vars cs ρ ≤ profileBase vars cs) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨booleanModes a, ?_⟩
    rw [profile_score]
    have hz : unsatisfied vars cs (booleanModes a) = 0 :=
      (unsatisfied_eq_zero_iff _ _ _).2 (by simpa only [boolean_satisfies] using ha)
    simp [hz]
  · rintro ⟨ρ, hρ⟩
    refine ⟨complete ρ, ?_⟩
    rw [profile_score] at hρ
    have hz : unsatisfied vars cs ρ = 0 := by omega
    have hh := (unsatisfied_eq_zero_iff _ _ _).1 hz
    intro c hc
    exact complete_preserves vars c ρ (hh c hc)

end OPR
