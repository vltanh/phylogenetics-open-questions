module
public import Mathlib
public noncomputable section

namespace MultifurcatingCounts
open Filter

abbrev V (n t : ℕ) := Fin (n+1+t)
abbrev Graph (n t : ℕ) := Finset (V n t × V n t)

def indeg {n t : ℕ} (G : Graph n t) (v : V n t) := (G.filter fun e => e.2 = v).card
def outdeg {n t : ℕ} (G : Graph n t) (v : V n t) := (G.filter fun e => e.1 = v).card

def Network {n t : ℕ} (U : Set ℕ) (mixed : Bool) (G : Graph n t) : Prop :=
  0 < n ∧ (∃ h : V n t → ℕ, ∀ e ∈ G, h e.1 < h e.2) ∧
  (∀ v : V n t, if v.val < n then indeg G v = 1 ∧ outdeg G v = 0
    else if v.val = n then indeg G v = 0 ∧ outdeg G v = 1
    else (indeg G v = 1 ∧ outdeg G v ∈ U) ∨
      (2 ≤ indeg G v ∧ (outdeg G v = 1 ∨ (mixed = true ∧ outdeg G v ∈ U)))) ∧
  ∀ v : V n t, n ≤ v.val → ∃ w, (v,w) ∈ G ∧ indeg G w = 1

def profileOK (d : List ℕ) : Prop := ∀ j ∈ d, 2 ≤ j

def hasProfile {n t : ℕ} (G : Graph n t) (d : List ℕ) : Prop := ∀ s : ℕ, 2 ≤ s →
  (Finset.univ.filter (fun v : V n t => indeg G v = s)).card = d.count s

def excess {n t : ℕ} (G : Graph n t) := ∑ v : V n t, (indeg G v - 1)

def RootDonors {n t : ℕ} (G : Graph n t) : Prop :=
  ∀ e ∈ G, 2 ≤ indeg G e.2 → ∃ root : V n t, root.val = n ∧
    Relation.ReflTransGen (fun a b => (a,b) ∈ G ∧ indeg G b = 1) root e.1

def graphCode {n t : ℕ} (G : Graph n t) : ℕ :=
  ∑ e ∈ G, 2^(e.1.val*(n+1+t)+e.2.val)

def Canonical {n t : ℕ} (G : Graph n t) : Prop :=
  ∀ π : Equiv.Perm (V n t), (∀ v, v.val ≤ n → π v = v) →
    graphCode G ≤ graphCode (G.image fun e => (π e.1, π e.2))

def countWhere (n bound : ℕ) (U : Set ℕ) (mixed : Bool)
    (p : (t : ℕ) → Graph n t → Prop) : ℕ := by
  classical
  exact ∑ t ∈ Finset.range (bound+1),
    ((Finset.univ : Finset (Graph n t)).filter fun G => Network U mixed G ∧ Canonical G ∧ p t G).card

def networkCount (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool) : ℕ :=
  countWhere n (n+d.sum) U mixed (fun _ G => hasProfile G d)

def rootCount (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool) : ℕ :=
  countWhere n (n+d.sum) U mixed (fun _ G => hasProfile G d ∧ RootDonors G)

def rankCount (n r : ℕ) (U : Set ℕ) (mixed : Bool) : ℕ :=
  countWhere n (n+2*r) U mixed (fun _ G => excess G = r)

def treeCount (n : ℕ) (U : Set ℕ) := networkCount n [] U false
def multiplicity (d : List ℕ) := ∏ s ∈ d.toFinset, (d.count s).factorial
def degreeFactor (d : List ℕ) := (d.map Nat.factorial).prod

abbrev Row (k : ℕ) := Fin k → ℕ
abbrev Index (k : ℕ) := Fin (k+1) → ℕ
abbrev Series (k : ℕ) := Index k → ℚ

def below {k : ℕ} (v : Index k) : Finset (Index k) :=
  Fintype.piFinset (fun i => Finset.range (v i+1))

def productCoeff {k : ℕ} (a b : Series k) (v : Index k) : ℚ :=
  ∑ w ∈ below v, a w * b (fun i => v i - w i)

def powerCoeff {k : ℕ} (a : Series k) : ℕ → Series k
  | 0 => fun v => if (∀ i, v i = 0) then 1 else 0
  | h+1 => productCoeff a (powerCoeff a h)

def index {k : ℕ} (n : ℕ) (a : Row k) : Index k := Fin.cases n a

def rootStep {k : ℕ} (U : Set ℕ) (a : Series k) (v : Index k) : ℚ := by
  classical
  exact (if v = index 1 (fun _ => 0) then 1 else 0) +
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      if (∀ j ∈ S, 0 < v j.succ) then
        ∑ h ∈ (Finset.Icc 1 (v 0)).filter (fun h => h+S.card ∈ U),
          powerCoeff a h (index (v 0) (fun j => v j.succ - if j ∈ S then 1 else 0)) /
            (h.factorial : ℚ)
      else 0

def iterateRoot {k : ℕ} (U : Set ℕ) : ℕ → Series k
  | 0 => fun _ => 0
  | h+1 => rootStep U (iterateRoot U h)

def localCoeff {k : ℕ} (U : Set ℕ) (v : Index k) : ℚ :=
  iterateRoot U (2*v 0 + (∑ j : Fin k, v j.succ) + 1) v

def matrices (d : List ℕ) : Finset (Fin (d.length+1) → Row d.length) := by
  classical
  let rows := Fintype.piFinset (fun j : Fin d.length => Finset.range (d.get j+1))
  exact (Fintype.piFinset (fun _ : Fin (d.length+1) => rows)).filter fun A =>
    (∀ j, ∑ i : Fin (d.length+1), A i j = d.get j) ∧
    ∃ h : Fin (d.length+1) → ℕ, ∀ i j, 0 < A i j → h i < h j.succ

def uniProduct : List (ℕ → ℚ) → ℕ → ℚ
  | [], n => if n=0 then 1 else 0
  | a::rest, n => ∑ m ∈ Finset.range (n+1), a m * uniProduct rest (n-m)

def formula (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool) : ℚ :=
  (n.factorial : ℚ) / (multiplicity d : ℚ) *
    ∑ A ∈ matrices d, uniProduct (List.ofFn fun i : Fin (d.length+1) => fun m =>
      let f := localCoeff U (index m (A i))
      if mixed = true ∧ i.val ≠ 0 then
        2*f - (if m=1 ∧ (∀ j, A i j=0) then 1 else 0)
      else f) n

def admissible (U : Set ℕ) : Prop := 2 ∈ U ∧ ∀ a ∈ U, 2 ≤ a
def phi (U : Set ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑' a : ℕ, if a ∈ U then x^a / (a.factorial : ℝ) else 0

def phiPrime (U : Set ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑' a : ℕ, if a+1 ∈ U then x^a / (a.factorial : ℝ) else 0

def rho (U : Set ℕ) (tau : ℝ) := tau - phi U tau
def g (mixed : Bool) (tau rho : ℝ) := if mixed then 2*tau-rho else tau

def mainTerm (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool) (tau : ℝ) : ℝ :=
  (treeCount n U : ℝ) * (g mixed tau (rho U tau))^d.length /
    ((multiplicity d : ℝ)*(degreeFactor d : ℝ)) * ((n : ℝ)/rho U tau)^d.sum

end MultifurcatingCounts

namespace MultifurcatingCountsChallenge
open MultifurcatingCounts Filter

theorem coefficient_equation {k : ℕ} {U : Set ℕ} (hU : admissible U) (v : Index k) :
    localCoeff U v = rootStep U (localCoeff U) v := by
  sorry

theorem exact_formula (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hn : 0 < n) (hd : profileOK d) (hU : admissible U) :
    (networkCount n d U mixed : ℚ) = formula n d U mixed := by
  sorry

theorem home_bound (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hn : 0 < n) (hd : profileOK d) (hU : admissible U) (hk : n ≤ d.length) :
    networkCount n d U mixed = 0 := by
  sorry

theorem fixed_profile (d : List ℕ) (U : Set ℕ) (mixed : Bool) (tau : ℝ)
    (hd : profileOK d) (hU : admissible U) (ht : 0 < tau) (hp : phiPrime U tau = 1) :
    Tendsto (fun n => (networkCount n d U mixed : ℝ) / mainTerm n d U mixed tau)
      atTop (nhds 1) := by
  sorry

theorem root_concentration (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hne : d ≠ []) (hd : profileOK d) (hU : admissible U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 - (rootCount n d U mixed : ℝ) / (networkCount n d U mixed : ℝ) ≤ c / Real.sqrt n := by
  sorry

theorem rank_total (r : ℕ) (U : Set ℕ) (mixed : Bool) (tau : ℝ)
    (hU : admissible U) (ht : 0 < tau) (hp : phiPrime U tau = 1) :
    Tendsto (fun n => (rankCount n r U mixed : ℝ) / mainTerm n (List.replicate r 2) U mixed tau)
      atTop (nhds 1) := by
  sorry

theorem binary_concentration (r : ℕ) (U : Set ℕ) (mixed : Bool) (hU : admissible U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 - (networkCount n (List.replicate r 2) U mixed : ℝ) / (rankCount n r U mixed : ℝ) ≤ c/n := by
  sorry

end MultifurcatingCountsChallenge
