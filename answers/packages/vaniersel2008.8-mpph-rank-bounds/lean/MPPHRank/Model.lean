module

public import Mathlib

public section

namespace MPPHRank

variable {I S K : Type*}

inductive Entry where
  | zero
  | one
  | het
  deriving DecidableEq

abbrev Hap (S : Type*) := S → Bool
abbrev GenoTable (I S : Type*) := I → S → Entry

def combined : Bool → Bool → Entry
  | false, false => .zero
  | true, true => .one
  | _, _ => .het

def Res (g : S → Entry) (a b : Hap S) : Prop :=
  ∀ j, g j = combined (a j) (b j)

def FourGameteFree (H : Finset (Hap S)) : Prop :=
  ∀ j k : S, j ≠ k → ∃ u v : Bool, ¬ ∃ h ∈ H, h j = u ∧ h k = v

def Explains (G : GenoTable I S) (H : Finset (Hap S)) : Prop :=
  ∀ i, ∃ a ∈ H, ∃ b ∈ H, Res (G i) a b

def FeasibleBudget (G : GenoTable I S) (B : ℕ) : Prop :=
  ∃ H : Finset (Hap S), Explains G H ∧ FourGameteFree H ∧ H.card ≤ B

noncomputable def phaseH [Fintype I] (a b : I → Hap S) : Finset (Hap S) := by
  classical
  exact Finset.univ.image a ∪ Finset.univ.image b

def Phases [Fintype I] (G : GenoTable I S) (a b : I → Hap S) : Prop :=
  (∀ i, Res (G i) (a i) (b i)) ∧ FourGameteFree (phaseH a b)

def affineH [Field K] (H : Finset (Hap S)) : Matrix (↑H) (Option S) K :=
  fun h j => match j with
    | none => 1
    | some x => if h.val x then 1 else 0

def alleleMatrix (G : GenoTable I S) : Matrix I (Option S) ℚ :=
  fun i j => match j with
    | none => 2
    | some x => match G i x with
      | .zero => 0
      | .one => 2
      | .het => 1

def heteroMatrix (G : GenoTable I S) : Matrix I S (ZMod 2) :=
  fun i j => if G i j = .het then 1 else 0

def IsHetero (G : GenoTable I S) (i : I) : Prop :=
  ∃ j, G i j = .het

def Dependency (G : GenoTable I S) (U : Finset I) : Prop :=
  U.Nonempty ∧ (∀ i ∈ U, IsHetero G i) ∧
    ∀ j, ∑ i ∈ U, heteroMatrix G i j = 0

def Circuit (G : GenoTable I S) (U : Finset I) : Prop :=
  Dependency G U ∧ ∀ V ⊂ U, ¬ Dependency G V

def Coloop (G : GenoTable I S) (i : I) : Prop :=
  IsHetero G i ∧ ¬ ∃ U, Dependency G U ∧ i ∈ U

noncomputable def coloopCount [Fintype I] (G : GenoTable I S) : ℕ := by
  classical
  exact (Finset.univ.filter (Coloop G)).card

noncomputable def forcedCount [Fintype I] (G : GenoTable I S) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => ¬ IsHetero G i)).card

def Edge (a b : I → Hap S) (i : I) (x y : Hap S) : Prop :=
  (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i)

def Reach (a b : I → Hap S) : Hap S → Hap S → Prop :=
  Relation.ReflTransGen (fun x y => ∃ i, Edge a b i x y)

def Bridge (a b : I → Hap S) (i : I) : Prop :=
  ¬ Relation.ReflTransGen (fun x y => ∃ j, j ≠ i ∧ Edge a b j x y) (a i) (b i)

noncomputable def pieces [Fintype I] (a b : I → Hap S) :
    Finset (Finset (Hap S)) := by
  classical
  let H := phaseH a b
  exact H.image (fun x => H.filter (Reach a b x))

def BipartitePiece (a b : I → Hap S) (component : Finset (Hap S)) : Prop :=
  ∃ color : Hap S → Bool, ∀ i,
    a i ∈ component → b i ∈ component → color (a i) ≠ color (b i)

noncomputable def bipartiteCount [Fintype I] (a b : I → Hap S) : ℕ := by
  classical
  exact ((pieces a b).filter (BipartitePiece a b)).card

noncomputable def pairIncidence [Fintype I] (a b : I → Hap S) (U : Finset I)
    (h : Hap S) : ℕ := by
  classical
  exact (U.filter (fun i => a i = h)).card + (U.filter (fun i => b i = h)).card

def cycleVertex (g q v : ℕ) : Hap (Fin (q * g)) :=
  fun j =>
    if j.val / g = v / g then
      if j.val % g = 0 then decide (v % g % 2 = 0)
      else decide (j.val % g = v % g)
    else false

def cycleSuccessor (g i : ℕ) : ℕ :=
  (i / g) * g + (i % g + 1) % g

def cycleTable (g q : ℕ) : GenoTable (Fin (q * g)) (Fin (q * g)) :=
  fun i j => combined (cycleVertex g q i.val j)
    (cycleVertex g q (cycleSuccessor g i.val) j)

abbrev Vertices (n : ℕ) := Fin n
abbrev EdgeSet (n : ℕ) := Finset (Vertices n × Vertices n)

def IsCover {n : ℕ} (E : EdgeSet n) (C : Finset (Vertices n)) : Prop :=
  ∀ f ∈ E, f.1 ∈ C ∨ f.2 ∈ C

abbrev CoverSite {n : ℕ} (E : EdgeSet n) :=
  Sum (Sum (Vertices n) (Vertices n)) (↑E)

def coverTable {n : ℕ} (E : EdgeSet n) (row : Sum (Vertices n) (↑E))
    (site : CoverSite E) : Entry :=
  match row, site with
  | .inl v, .inl (.inl u) => if u = v then .one else .zero
  | .inl v, .inl (.inr u) => if u = v then .one else .zero
  | .inr f, .inl (.inl u) => if u = f.val.1 ∨ u = f.val.2 then .het else .zero
  | .inr f, .inr e => if f = e then .het else .zero
  | _, _ => .zero

end MPPHRank
