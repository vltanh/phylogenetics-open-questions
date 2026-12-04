module
public import Mathlib
@[expose] public noncomputable section
namespace SecondaryCut
def edit (d : Option α → Option α → Nat) : List α → List α → Nat
  | [],ys => (ys.map (fun b => d none (some b))).sum
  | x::xs,[] => d (some x) none + edit d xs []
  | x::xs,y::ys => min (d (some x) (some y) + edit d xs ys)
      (min (d (some x) none + edit d xs (y::ys)) (d none (some y) + edit d (x::xs) ys))
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

def secondary (d : Option α → Option α → Nat) (x y : List α) (i j : Nat) :=
  edit d (x.take i) (y.take j) + edit d (x.drop i) (y.drop j) - edit d x y
def IsMetricCost (d : β → β → Nat) := (∀ x y, d x y = 0 ↔ x=y) ∧
  (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

inductive Letter (ι : Type) where | marker | reg (owner : ι) (odd : Bool)
deriving DecidableEq
open Letter
def regular (v : ι) : List (Letter ι) := [reg v true,reg v false,reg v true]
def anchor (ι : Type) : List (Letter ι) := List.replicate 4 marker
def metric [DecidableEq ι] (near : ι → ι → Bool) (x y : Option (Letter ι)) : Nat :=
  if x=y then 0 else match x,y with
    | some (.reg u b),some (.reg v c) => if b≠c ∧ near u v = true then 1 else 2
    | _,_ => 1

abbrev CutPos := Fin 4
def edgeTable (i j : CutPos) : Nat :=
  ![![0,0,1,2],![0,1,0,1],![1,0,1,0],![2,1,0,0]] i j
def guard (c : CutPos) : Nat := if c=0 ∨ c=3 then 1 else 0
abbrev V (n : Nat) := Fin n
abbrev Graph (n : Nat) := Finset (V n × V n)
def canonical (G : Graph n) := ∀ e ∈ G, e.1 < e.2
def adj (G : Graph n) (u v : V n) : Bool := decide ((u,v)∈G ∨ (v,u)∈G)
def neighbors (G : Graph n) (u : V n) := Finset.univ.filter (fun v => adj G u v)
def subcubic (G : Graph n) := ∀ u, (neighbors G u).card ≤ 3
def proper (G : Graph n) (color : V n → Fin 4) := ∀ e ∈ G, color e.1 ≠ color e.2
def pairs (n : Nat) : Graph n := Finset.univ.filter (fun p => p.1 < p.2)

def tableCost (G : Graph n) (c : V n → CutPos) :=
  (∑ v, guard (c v)) + ∑ p ∈ G, edgeTable (c p.1) (c p.2)

def wordCost {ι : Type} [DecidableEq ι] (near : ι → ι → Bool) (owner : V n → ι)
    (paid : Graph n) (c : V n → CutPos) :=
  let d := metric near
  (∑ v, secondary d (anchor ι) (regular (owner v)) 2 (c v).val) +
  ∑ p ∈ paid, secondary d (regular (owner p.1)) (regular (owner p.2)) (c p.1).val (c p.2).val

def weightedCost (G : Graph n) (color : V n → Fin 4) := wordCost (fun _ _ => true) color G
def uniformCost (G : Graph n) := wordCost (adj G) id (pairs n)
def encode (b : V n → Bool) (v : V n) : CutPos := if b v then 1 else 2
def cutSize (G : Graph n) (b : V n → Bool) := (G.filter fun p => b p.1 ≠ b p.2).card
def maxCut (G : Graph n) := Finset.univ.sup (cutSize G)
def minCost (f : (V n → CutPos) → Nat) := Finset.univ.inf' Finset.univ_nonempty f
def incident (G : Graph n) (c : V n → CutPos) (v : V n) (i : CutPos) :=
  ∑ u ∈ neighbors G v, edgeTable i (c u)
def repairAt (G : Graph n) (v : V n) (c : V n → CutPos) :=
  if c v=1 ∨ c v=2 then c else
    Function.update c v (if incident G c v 1 ≤ incident G c v 2 then 1 else 2)
def repair (G : Graph n) (c : V n → CutPos) :=
  (List.finRange n).foldl (fun curr v => repairAt G v curr) c
def decode (G : Graph n) (c : V n → CutPos) (v : V n) := decide (repair G c v = 1)

-- The anchor is held separately, including when its word also occurs among the others.
def feasible (rows : V n → List α) (c : V n → Nat) := ∀ i, c i ≤ (rows i).length
def factCost (d : Option α → Option α → Nat) (a : List α) (h : Nat) (anchorWeight : ℝ)
    (rows : V n → List α) (w : V n → ℝ) (c : V n → Nat) : ℝ :=
  (∑ i, anchorWeight*w i*secondary d a (rows i) h (c i)) +
  ∑ e ∈ pairs n, w e.1*w e.2*secondary d (rows e.1) (rows e.2) (c e.1) (c e.2)
def types [DecidableEq α] (rows : V n → List α) := Finset.univ.image rows
def mass [DecidableEq α] (rows : V n → List α) (w : V n → ℝ) (t : List α) :=
  ∑ i, if rows i=t then w i else 0
def groupCost [DecidableEq α] (d : Option α → Option α → Nat) (a : List α)
    (h : Nat) (anchorWeight : ℝ) (rows : V n → List α) (w : V n → ℝ) (g : List α → Nat) : ℝ :=
  let T := types rows
  let W := mass rows w
  (∑ t ∈ T, anchorWeight*W t*secondary d a t h (g t)) +
  (∑ t ∈ T, ∑ u ∈ T, W t*W u*secondary d t u (g t) (g u))/2
end SecondaryCut

namespace SecondaryCutChallenge
open SecondaryCut

theorem forced_excess (d : Option α → Option α → Nat) (x y : List α) (i j : Nat) :
    secondary d x y i j + edit d x y =
    edit d (x.take i) (y.take j) + edit d (x.drop i) (y.drop j) := by
  sorry

theorem genuine_metric [DecidableEq ι] (near : ι → ι → Bool)
    (sym : ∀ u v, near u v = near v u) : IsMetricCost (metric near) := by
  sorry

theorem anchor_values [DecidableEq ι] (near : ι → ι → Bool) (u : ι) (j : CutPos) :
    secondary (metric near) (anchor ι) (regular u) 2 j.val = guard j := by
  sorry

theorem edge_values [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = true) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = edgeTable i j := by
  sorry

theorem nonedge_zero [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = false) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = 0 := by
  sorry

theorem four_color (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    ∃ colors : V n → Fin 4, proper G colors := by
  sorry

theorem word_realizations (G : Graph n) (color : V n → Fin 4) (hg : canonical G)
    (hc : proper G color) (c : V n → CutPos) :
    weightedCost G color c = tableCost G c ∧ uniformCost G c = tableCost G c := by
  sorry

theorem complementary (j : CutPos) : edgeTable 1 j + edgeTable 2 j = 1 := by
  sorry

theorem repair_step (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (c : V n → CutPos) (v : V n) :
    tableCost G (repairAt G v c) ≤ tableCost G c := by
  sorry

theorem repaired (G : Graph n) (hg : canonical G) (hd : subcubic G) (c : V n → CutPos) :
    repair G c = encode (decode G c) ∧ tableCost G (repair G c) ≤ tableCost G c := by
  sorry

theorem internal_value (G : Graph n) (b : V n → Bool) :
    tableCost G (encode b) + cutSize G b = G.card := by
  sorry

theorem optimum (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    minCost (tableCost G) + maxCut G = G.card := by
  sorry

theorem l_reduction (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (color : V n → Fin 4) (hc : proper G color) (c : V n → CutPos) :
    let M := maxCut G
    let k := cutSize G (decode G c)
    minCost (weightedCost G color) ≤ M ∧ minCost (uniformCost G) ≤ M ∧
      M-k ≤ weightedCost G color c - minCost (weightedCost G color) ∧
      M-k ≤ uniformCost G c - minCost (uniformCost G) := by
  sorry

theorem same_word_zero (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (w : List α) (i : Nat) : secondary d w w i i = 0 := by
  sorry

theorem coalesce [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (h₀ : 0 ≤ anchorWeight) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (c : V n → Nat) (hc : feasible rows c) :
    ∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧
      factCost d a h anchorWeight rows w (fun i => g (rows i)) ≤ factCost d a h anchorWeight rows w c := by
  sorry

theorem aggregated_value [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (rows : V n → List α) (w : V n → ℝ) (g : List α → Nat) :
    groupCost d a h anchorWeight rows w g = factCost d a h anchorWeight rows w (fun i => g (rows i)) := by
  sorry

theorem exact_type_search [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (h₀ : 0 ≤ anchorWeight) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (U : ℝ) :
    (∃ c, feasible rows c ∧ factCost d a h anchorWeight rows w c ≤ U) ↔
    (∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧ groupCost d a h anchorWeight rows w g ≤ U) := by
  sorry

end SecondaryCutChallenge
