module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace SignedMeans

open scoped BigOperators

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
  separator : ℝ

structure Core where
  anchorLength : ℝ
  modules : List Module

abbrev Coordinates (P : Core) := Fin P.modules.length → ℝ

def PositiveCore (P : Core) : Prop :=
  0 < P.anchorLength ∧ 2 ≤ P.modules.length ∧
  ∀ m ∈ P.modules, 0 < m.alpha ∧ 0 < m.beta ∧ 0 < m.separator

def Guarded (P : Core) (threshold : ℝ) : Prop :=
  threshold < P.anchorLength ∧
  ∀ m ∈ P.modules, threshold < m.alpha ∧ threshold < m.beta

def leftAnchors (i : Nat) : Finset Label := {6 * i + 1, 6 * i + 2}
def rightAnchors (i : Nat) : Finset Label := {6 * i + 3, 6 * i + 4}
def localAnchor (i : Nat) : Label := 6 * i + 5
def mobile (i : Nat) : Label := 6 * i + 6
def localAnchors (i : Nat) : Finset Label :=
  insert (localAnchor i) (leftAnchors i ∪ rightAnchors i)

noncomputable def Chart (P : Core) (x : Coordinates P) : State := by
  classical
  let indices := List.finRange P.modules.length
  let included := fun (i : Fin P.modules.length) => if x i = 0 then [] else [mobile i]
  let leaves : Finset Label := (0 :: (indices.flatMap fun i =>
    (localAnchors i.val).toList ++ included i)).toFinset
  let weighted := [(splitOf leaves {0}, P.anchorLength)] ++
    (indices.flatMap fun i =>
      let m := P.modules.get i
      let a := if 0 < x i then insert (mobile i) (leftAnchors i) else leftAnchors i
      let b := if x i < 0 then insert (mobile i) (rightAnchors i) else rightAnchors i
      let g := localAnchors i ∪ (included i).toFinset
      let tips := ((localAnchors i).toList.map fun l => (splitOf leaves {l}, P.anchorLength))
      let mobileTip := ((included i).map fun l => (splitOf leaves {l}, |x i|))
      tips ++ mobileTip ++ [(splitOf leaves g, m.separator),
        (splitOf leaves a, m.alpha), (splitOf leaves b, m.beta)])
  exact ⟨leaves, (weighted.map Prod.fst).toFinset,
    fun s => ((weighted.filter fun entry => decide (entry.1 = s)).map Prod.snd).sum⟩

noncomputable def dot {P : Core} (x y : Coordinates P) : ℝ := ∑ i, x i * y i

noncomputable def NormSq {P : Core} (x : Coordinates P) : ℝ := dot x x

noncomputable def DistanceSq {P : Core} (x y : Coordinates P) : ℝ :=
  NormSq (fun i => x i - y i)

def AtRadius {P : Core} (x : Coordinates P) (r : ℝ) : Prop := NormSq x ≤ r^2

def ValidWeights {n : Nat} (w : Fin n → ℝ) : Prop :=
  (∀ j, 0 < w j) ∧ (∑ j, w j) = 1

noncomputable def SignedMean {P : Core} {n : Nat}
    (w : Fin n → ℝ) (x : Fin n → Coordinates P) : Coordinates P :=
  fun i => ∑ j, w j * x j i

noncomputable def FrechetCost (P : Core) {n : Nat}
    (w : Fin n → ℝ) (x : Fin n → Coordinates P) (Y : State) : ℝ :=
  ∑ j, w j * (TowerDistance (Chart P (x j)) Y)^2

noncomputable def affineProject {P : Core} (mean x unit : Coordinates P) : Coordinates P :=
  fun i => mean i + dot (fun h => x h - mean h) unit * unit i

noncomputable def Rayleigh {P : Core} {n : Nat}
    (w : Fin n → ℝ) (x : Fin n → Coordinates P) (unit : Coordinates P) : ℝ :=
  ∑ j, w j * (dot (fun i => x j i - SignedMean w x i) unit)^2

end SignedMeans

namespace SignedMeansChallenge

open SignedMeans

open scoped BigOperators

theorem signed_chart_isometry (P : Core) (hP : PositiveCore P) (r : ℝ)
    (hr : 0 ≤ r) (hGuarded : Guarded P (2 * r))
    (x y : Coordinates P) (hx : AtRadius x r) (hy : AtRadius y r) :
    TowerDistance (Chart P x) (Chart P y) = Real.sqrt (DistanceSq x y) := by
  sorry

theorem signed_mean_globally_optimal (P : Core) (hP : PositiveCore P)
    (r : ℝ) (hr : 0 ≤ r) (hGuarded : Guarded P (3 * r))
    (n : Nat) (w : Fin n → ℝ) (hW : ValidWeights w)
    (x : Fin n → Coordinates P) (hx : ∀ j, AtRadius (x j) r) :
    FrechetCost P w x (Chart P (SignedMean w x)) =
        (∑ j, w j * DistanceSq (x j) (SignedMean w x)) ∧
    ∀ Y : State, WellFormed Y →
      FrechetCost P w x (Chart P (SignedMean w x)) ≤ FrechetCost P w x Y := by
  sorry

theorem signed_mean_unique_in_quotient (P : Core) (hP : PositiveCore P)
    (r : ℝ) (hr : 0 ≤ r) (hGuarded : Guarded P (3 * r))
    (n : Nat) (w : Fin n → ℝ) (hW : ValidWeights w)
    (x : Fin n → Coordinates P) (hx : ∀ j, AtRadius (x j) r)
    (Y : State) (hY : WellFormed Y)
    (hMin : FrechetCost P w x Y = FrechetCost P w x (Chart P (SignedMean w x))) :
    TowerDistance Y (Chart P (SignedMean w x)) = 0 := by
  sorry

theorem principal_chart_fit (P : Core) (hP : PositiveCore P)
    (r : ℝ) (hr : 0 ≤ r) (hGuarded : Guarded P (3 * r))
    (n : Nat) (w : Fin n → ℝ) (hW : ValidWeights w)
    (x : Fin n → Coordinates P) (hx : ∀ j, AtRadius (x j) r)
    (unit : Coordinates P) (hUnit : NormSq unit = 1)
    (hMax : ∀ v : Coordinates P, NormSq v = 1 → Rayleigh w x v ≤ Rayleigh w x unit) :
    ∀ other : Coordinates P, NormSq other = 1 →
      (∑ j, w j * (TowerDistance (Chart P (x j))
          (Chart P (affineProject (SignedMean w x) (x j) unit)))^2) ≤
      ∑ j, w j * (TowerDistance (Chart P (x j))
          (Chart P (affineProject (SignedMean w x) (x j) other)))^2 := by
  sorry

end SignedMeansChallenge
