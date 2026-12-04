module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace ProtectedBlocks

abbrev Label := Nat
abbrev Split := Finset (Finset Label)

def splitOf (leaves part : Finset Label) : Split := {part, leaves \ part}

def ValidSplit (leaves : Finset Label) (s : Split) : Prop :=
  ∃ part : Finset Label, part ⊆ leaves ∧ part.Nonempty ∧ (leaves \ part).Nonempty ∧
    s = splitOf leaves part

def Internal (leaves : Finset Label) (s : Split) : Prop :=
  ValidSplit leaves s ∧ ∀ part ∈ s, 2 ≤ part.card

def Compatible (s t : Split) : Prop :=
  ∃ a ∈ s, ∃ b ∈ t, Disjoint a b

def Restrict (s : Split) (retained : Finset Label) : Split :=
  s.image (fun part => part ∩ retained)

structure State where
  leaves : Finset Label
  positive : Finset Split
  len : Split → ℝ

def WellFormed (T : State) : Prop :=
  (∀ s, 0 ≤ T.len s ∧ (s ∈ T.positive ↔ 0 < T.len s)) ∧
  (∀ s ∈ T.positive, ValidSplit T.leaves s) ∧
  ∀ s ∈ T.positive, ∀ t ∈ T.positive, Compatible s t

noncomputable def pendant (T : State) (a : Label) : ℝ := by
  classical
  exact if a ∈ T.leaves then T.len (splitOf T.leaves {a}) else 0

noncomputable def fiberNorm (T : State) (retained : Finset Label) (s : Split) : ℝ :=
  Real.sqrt (∑ e ∈ T.positive.filter (fun e => Restrict e retained = s), (T.len e)^2)

def OrthantStep (T U : State) : Prop :=
  T.leaves = U.leaves ∧
  ∀ s ∈ T.positive ∪ U.positive, ∀ t ∈ T.positive ∪ U.positive, Compatible s t

noncomputable def OrthantCost (T U : State) : ℝ :=
  Real.sqrt (∑ s ∈ T.positive ∪ U.positive, (T.len s - U.len s)^2)

def Prune (T U : State) : Prop :=
  U.leaves ⊆ T.leaves ∧
  (∀ a ∈ T.leaves, a ∉ U.leaves → pendant T a = 0) ∧
  (∀ s ∈ T.positive, Internal T.leaves s → Internal U.leaves (Restrict s U.leaves)) ∧
  ∀ s, ValidSplit U.leaves s → U.len s = fiberNorm T U.leaves s

def Adjacent (T U : State) : Prop := OrthantStep T U ∨ Prune T U ∨ Prune U T

noncomputable def stepCost (T U : State) : ℝ := by
  classical
  exact if OrthantStep T U then OrthantCost T U else 0

def pairs (path : List State) : List (State × State) :=
  path.zip (path.drop 1)

def Connects (T U : State) (path : List State) : Prop :=
  path.head? = some T ∧ path.getLast? = some U ∧
  (∀ V ∈ path, WellFormed V) ∧
  ∀ e ∈ pairs path, Adjacent e.1 e.2

noncomputable def pathLength (path : List State) : ℝ :=
  ((pairs path).map fun e => stepCost e.1 e.2).sum

noncomputable def TowerDistance (T U : State) : ℝ :=
  sInf { length | ∃ path : List State, Connects T U path ∧ pathLength path = length }

structure Module where
  alpha : ℝ
  beta : ℝ
  alphaEnd : ℝ
  betaEnd : ℝ
  p : ℝ
  q : ℝ
  separator : ℝ

structure Template where
  anchorLength : ℝ
  modules : List Module

def ParamsPositive (P : Template) : Prop :=
  0 < P.anchorLength ∧ 2 ≤ P.modules.length ∧
  ∀ m ∈ P.modules, 0 < m.alpha ∧ 0 < m.beta ∧ 0 < m.alphaEnd ∧
    0 < m.betaEnd ∧ 0 < m.p ∧ 0 < m.q ∧ 0 < m.separator

def leftAnchors (i : Nat) : Finset Label := {6 * i + 1, 6 * i + 2}
def rightAnchors (i : Nat) : Finset Label := {6 * i + 3, 6 * i + 4}
def localAnchor (i : Nat) : Label := 6 * i + 5
def mobile (i : Nat) : Label := 6 * i + 6
def localAnchors (i : Nat) : Finset Label :=
  insert (localAnchor i) (leftAnchors i ∪ rightAnchors i)
def allLeaves (P : Template) : Finset Label := Finset.range (6 * P.modules.length + 1)

noncomputable def Endpoint (P : Template) (after : Bool) : State :=
  let leaves := allLeaves P
  let weighted := [(splitOf leaves {0}, P.anchorLength)] ++
    (P.modules.zipIdx.flatMap fun entry =>
      let m := entry.1
      let i := entry.2
      let a := if after then leftAnchors i else insert (mobile i) (leftAnchors i)
      let b := if after then insert (mobile i) (rightAnchors i) else rightAnchors i
      let pendants := ((localAnchors i).toList.map fun l => (splitOf leaves {l}, P.anchorLength))
      pendants ++ [(splitOf leaves {mobile i}, if after then m.q else m.p),
        (splitOf leaves (insert (mobile i) (localAnchors i)), m.separator),
        (splitOf leaves a, if after then m.alphaEnd else m.alpha),
        (splitOf leaves b, if after then m.betaEnd else m.beta)])
  ⟨leaves, (weighted.map Prod.fst).toFinset,
    fun s => ((weighted.filter fun entry => decide (entry.1 = s)).map Prod.snd).sum⟩

def KeepSq (m : Module) : ℝ :=
  (m.alpha + m.betaEnd)^2 + m.alphaEnd^2 + m.beta^2 + (m.p - m.q)^2

def DropSq (m : Module) : ℝ :=
  (m.p + m.q)^2 + (m.alpha - m.alphaEnd)^2 + (m.beta - m.betaEnd)^2

noncomputable def OptSq (P : Template) : ℝ :=
  (P.modules.map fun m => min (KeepSq m) (DropSq m)).sum

def Protected (P : Template) : Prop :=
  Real.sqrt (OptSq P) < 2 * P.anchorLength ∧
  ∀ m ∈ P.modules, Real.sqrt (OptSq P) < 2 * m.separator

def Example : Template :=
  ⟨5, [⟨10, 10, 10, 10, 1, 3, 5⟩, ⟨10, 10, 10, 10, 3, 1, 5⟩]⟩

end ProtectedBlocks

namespace ProtectedBlocksChallenge

open ProtectedBlocks

theorem fiber_norm_invariant_under_pruning (T U : State) (hT : WellFormed T)
    (hU : WellFormed U) (jump : Prune T U) (W : Finset Label) (hW : W ⊆ U.leaves)
    (s : Split) (hs : Internal W s) :
    fiberNorm T W s = fiberNorm U W s := by
  sorry

theorem protected_module_path_attains_sum (P : Template) (hP : ParamsPositive P) :
    ∃ path : List State, Connects (Endpoint P false) (Endpoint P true) path ∧
      pathLength path = Real.sqrt (OptSq P) := by
  sorry

theorem protected_module_distance (P : Template) (hP : ParamsPositive P)
    (hProtect : Protected P) :
    TowerDistance (Endpoint P false) (Endpoint P true) = Real.sqrt (OptSq P) := by
  sorry

theorem two_module_shortcuts_must_be_staggered :
    TowerDistance (Endpoint Example false) (Endpoint Example true) = Real.sqrt 32 ∧
    ∀ path : List State, Connects (Endpoint Example false) (Endpoint Example true) path →
      (∃ T ∈ path, mobile 0 ∉ T.leaves ∧ mobile 1 ∉ T.leaves) →
      Real.sqrt 40 ≤ pathLength path := by
  sorry

end ProtectedBlocksChallenge
