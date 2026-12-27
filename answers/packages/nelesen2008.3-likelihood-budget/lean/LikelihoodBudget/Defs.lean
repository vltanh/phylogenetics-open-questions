module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace LikelihoodBudget

abbrev Prefix (s : ℕ) := Fin s → ℕ
abbrev Mask (s : ℕ) := Finset (Fin s)
abbrev Path (s : ℕ) := List (Mask s)
abbrev Residue (s : ℕ) := Fin s × ℕ
abbrev Pair (s : ℕ) := Residue s × Residue s

def start (s : ℕ) : Prefix s := fun _ => 0

def advance {s : ℕ} (p : Prefix s) (S : Mask s) : Prefix s :=
  fun i => p i + if i ∈ S then 1 else 0

def consumed {s : ℕ} (p : Prefix s) (r : Residue s) : Prop := r.2 < p r.1

def atColumn {s : ℕ} (p : Prefix s) (S : Mask s) (r : Residue s) : Prop :=
  r.1 ∈ S ∧ r.2 = p r.1

def validStep {s : ℕ} (lengths p : Prefix s) (S : Mask s) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, p i < lengths i

def validFrom {s : ℕ} (lengths : Prefix s) : Prefix s → Path s → Prop
  | p, [] => p = lengths
  | p, S :: rest => validStep lengths p S ∧ validFrom lengths (advance p S) rest

noncomputable def columnPairs {s : ℕ} (p : Prefix s) (S : Mask s) : Finset (Pair s) := by
  classical
  exact ((S.product S).filter (fun v => v.1 < v.2)).image
    (fun v => ((v.1, p v.1), (v.2, p v.2)))

noncomputable def pairSet {s : ℕ} : Prefix s → Path s → Finset (Pair s)
  | _, [] => ∅
  | p, S :: rest => columnPairs p S ∪ pairSet (advance p S) rest

noncomputable def lostStep {s : ℕ} (R : Finset (Pair s)) (p : Prefix s) (S : Mask s) : ℕ := by
  classical
  exact (R.filter (fun pair =>
    ¬ consumed p pair.1 ∧ ¬ consumed p pair.2 ∧
    ((atColumn p S pair.1 ∧ ¬ atColumn p S pair.2) ∨
     (atColumn p S pair.2 ∧ ¬ atColumn p S pair.1)))).card

noncomputable def falseStep {s : ℕ} (R : Finset (Pair s)) (p : Prefix s) (S : Mask s) : ℕ :=
  (columnPairs p S \ R).card

noncomputable def spent {s : ℕ} (R : Finset (Pair s)) : Prefix s → Path s → ℕ × ℕ
  | _, [] => (0, 0)
  | p, S :: rest =>
    let tail := spent R (advance p S) rest
    (lostStep R p S + tail.1, falseStep R p S + tail.2)

noncomputable def ratio {s : ℕ} (score : Prefix s → Mask s → ℝ) : Prefix s → Path s → ℝ
  | _, [] => 1
  | p, S :: rest => score p S * ratio score (advance p S) rest

noncomputable def optimal {s : ℕ} (lengths : Prefix s) (ref : Finset (Pair s))
    (score : Prefix s → Mask s → ℝ) : ℕ → Prefix s → ℕ → ℕ → ℝ
  | 0, p, _, _ => if p = lengths then 1 else 0
  | fuel + 1, p, b, f => by
    classical
    exact if p = lengths then 1 else
      ((Finset.univ : Finset (Mask s)).image fun S =>
          if validStep lengths p S ∧ lostStep ref p S ≤ b ∧ falseStep ref p S ≤ f then
            score p S * optimal lengths ref score fuel (advance p S)
              (b - lostStep ref p S) (f - falseStep ref p S)
          else 0).sup' (by exact Finset.univ_nonempty.image _ ) id

def feasible {s : ℕ} (lengths : Prefix s) (R : Path s) (b f : ℕ) (A : Path s) : Prop :=
  validFrom lengths (start s) A ∧
    (pairSet (start s) R \ pairSet (start s) A).card ≤ b ∧
    (pairSet (start s) A \ pairSet (start s) R).card ≤ f

abbrev DNA := Fin 4
abbrev QuartetColumn := Fin 4 → Option DNA

def toyRaw (i : Fin 4) (p : ℕ) : DNA :=
  if p = 0 then
    if i.val < 2 then 0 else 1
  else if i.val < 2 then 1 else 0

def toyReference : Path 4 := [Finset.univ, Finset.univ]

def toyLengths : Prefix 4 := fun _ => 2

def toyColumn (p : Prefix 4) (S : Mask 4) : QuartetColumn :=
  fun i => if i ∈ S then some (toyRaw i (p i)) else none

noncomputable def transition (q : ℝ) (a b : DNA) : ℝ :=
  (1-q)/4 + (if a = b then q else 0)

noncomputable def mass (partner : Fin 4) (q : Fin 5 → ℝ) (c : QuartetColumn) : ℝ :=
  ∑ x : DNA, ∑ y : DNA, (1/4) * transition (q 4) x y *
    ∏ i : Fin 4, (c i).elim 1
      (fun b => transition (q (Fin.castLE (by decide) i))
        (if i = 0 ∨ i = partner then x else y) b)

noncomputable def scoreFor (partner : Fin 4) (q r : Fin 5 → ℝ) (p : Prefix 4)
    (S : Mask 4) : ℝ := mass partner r (toyColumn p S) / mass 1 q (toyColumn p S)

noncomputable def toyLikelihood (partner : Fin 4) (q : Fin 5 → ℝ) (A : Path 4) : ℝ :=
  ratio (fun p S => mass partner q (toyColumn p S)) (start 4) A

def toyTie : Path 4 := [{3}, {0,1,2,3}, {0,1,2}]

def toyFlip : Path 4 := [{1,2}, {0,1,2,3}, {0,3}]

def cube (q : Fin 5 → ℝ) : Prop := ∀ e, q e ∈ Set.Icc 0 1

noncomputable def fittedTarget : Fin 5 → ℝ := ![7/8,7/8,7/8,7/8,1/4]

end LikelihoodBudget
