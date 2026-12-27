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

namespace MPPHRankChallenge

open MPPHRank

variable {I S K : Type*} [Fintype I] [Fintype S]

theorem affine_rank [Field K] (H : Finset (Hap S)) (hH : FourGameteFree H) :
    (affineH (K := K) H).rank = H.card := by
  sorry

theorem rank_identities (G : GenoTable I S) (a b : I → Hap S)
    (hP : Phases G a b) :
    (alleleMatrix G).rank + bipartiteCount a b = (phaseH a b).card ∧
    (heteroMatrix G).rank + (pieces a b).card = (phaseH a b).card := by
  sorry

theorem dependencies_and_bridges (G : GenoTable I S) (a b : I → Hap S)
    (hP : Phases G a b) (hD : Function.Injective G) :
    (∀ U, U.Nonempty → (∀ i ∈ U, IsHetero G i) →
      (Dependency G U ↔ ∀ h, Even (pairIncidence a b U h))) ∧
    (∀ i, Coloop G i ↔ Bridge a b i) := by
  sorry

theorem feasible_output_bounds (g : ℕ) (G : GenoTable I S) (a b : I → Hap S)
    (hP : Phases G a b) (hD : Function.Injective G) (hg : 4 ≤ g)
    (he : Even g) (hC : ∀ U, Circuit G U → Even U.card → g ≤ U.card) :
    let N := (phaseH a b).card
    let r := (alleleMatrix G).rank
    let s := (heteroMatrix G).rank
    let B := coloopCount G
    let t := forcedCount G
    N ≤ r + s ∧ N ≤ 2 * r - t ∧
      N ≤ r + (r + (g - 2) * B - t) / (g - 1) := by
  sorry

theorem bridge_free_approximation (g : ℕ) (G : GenoTable I S) (a b : I → Hap S)
    (H : Finset (Hap S)) (hP : Phases G a b) (hD : Function.Injective G)
    (hH : Explains G H) (hB : coloopCount G = 0) (hg : 4 ≤ g)
    (he : Even g) (hC : ∀ U, Circuit G U → Even U.card → g ≤ U.card) :
    (g - 1) * (phaseH a b).card ≤ g * H.card := by
  sorry

theorem sharp_cycle_family (g q : ℕ) (hg : 4 ≤ g) (he : Even g) (hq : 0 < q) :
    let G := cycleTable g q
    Function.Injective G ∧ coloopCount G = 0 ∧
    (alleleMatrix G).rank = (g - 1) * q ∧
    (heteroMatrix G).rank = (g - 1) * q ∧
    (∀ U, Circuit G U → g ≤ U.card) ∧ (∃ U, Circuit G U ∧ U.card = g) ∧
    FeasibleBudget G ((g - 1) * q + 1) ∧ ¬ FeasibleBudget G ((g - 1) * q) ∧
    (∃ a b, Phases G a b ∧ (phaseH a b).card = g * q) := by
  sorry

theorem cover_cost_shift (n : ℕ) (E : EdgeSet n)
    (hE : ∀ e ∈ E, e.1 < e.2) (B : ℕ) :
    FeasibleBudget (coverTable E) (n + E.card + B) ↔
      ∃ C : Finset (Fin n), IsCover E C ∧ C.card ≤ B := by
  sorry

theorem cover_distortion (v e τ N : ℕ) (eps : ℚ) (heps : 0 ≤ eps)
    (hcard : 2 * e = 3 * v) (hcover : e ≤ 3 * τ)
    (hbase : v + e ≤ N)
    (hN : (N : ℚ) ≤ (1 + eps) * ((v + e + τ : ℕ) : ℚ)) :
    ((N - (v + e) : ℕ) : ℚ) ≤ (1 + 6 * eps) * (τ : ℚ) := by
  sorry

end MPPHRankChallenge
