module
public import SecondaryCut.Results
public section
noncomputable section

namespace SecondaryCutChallenge
open SecondaryCut

theorem forced_excess (d : Option α → Option α → Nat) (x y : List α) (i j : Nat) :
    secondary d x y i j + edit d x y =
    edit d (x.take i) (y.take j) + edit d (x.drop i) (y.drop j) := by
  exact SecondaryCut.forced_excess d x y i j

theorem genuine_metric [DecidableEq ι] (near : ι → ι → Bool)
    (sym : ∀ u v, near u v = near v u) : IsMetricCost (metric near) := by
  exact SecondaryCut.genuine_metric near sym

theorem anchor_values [DecidableEq ι] (near : ι → ι → Bool) (u : ι) (j : CutPos) :
    secondary (metric near) (anchor ι) (regular u) 2 j.val = guard j := by
  exact SecondaryCut.anchor_values near u j

theorem edge_values [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = true) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = edgeTable i j := by
  exact SecondaryCut.edge_values near u v huv hnear i j

theorem nonedge_zero [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = false) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = 0 := by
  exact SecondaryCut.nonedge_zero near u v huv hnear i j

theorem four_color (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    ∃ colors : V n → Fin 4, proper G colors := by
  exact SecondaryCut.four_color G hg hd

theorem word_realizations (G : Graph n) (color : V n → Fin 4) (hg : canonical G)
    (hc : proper G color) (c : V n → CutPos) :
    weightedCost G color c = tableCost G c ∧ uniformCost G c = tableCost G c := by
  exact SecondaryCut.word_realizations G color hg hc c

theorem complementary (j : CutPos) : edgeTable 1 j + edgeTable 2 j = 1 := by
  exact SecondaryCut.complementary j

theorem repair_step (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (c : V n → CutPos) (v : V n) :
    tableCost G (repairAt G v c) ≤ tableCost G c := by
  exact SecondaryCut.repair_step G hg hd c v

theorem repaired (G : Graph n) (hg : canonical G) (hd : subcubic G) (c : V n → CutPos) :
    repair G c = encode (decode G c) ∧ tableCost G (repair G c) ≤ tableCost G c := by
  exact SecondaryCut.repaired G hg hd c

theorem internal_value (G : Graph n) (b : V n → Bool) :
    tableCost G (encode b) + cutSize G b = G.card := by
  exact SecondaryCut.internal_value G b

theorem optimum (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    minCost (tableCost G) + maxCut G = G.card := by
  exact SecondaryCut.optimum G hg hd

theorem l_reduction (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (color : V n → Fin 4) (hc : proper G color) (c : V n → CutPos) :
    let M := maxCut G
    let k := cutSize G (decode G c)
    minCost (weightedCost G color) ≤ M ∧ minCost (uniformCost G) ≤ M ∧
      M-k ≤ weightedCost G color c - minCost (weightedCost G color) ∧
      M-k ≤ uniformCost G c - minCost (uniformCost G) := by
  exact SecondaryCut.l_reduction G hg hd color hc c

theorem same_word_zero (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (w : List α) (i : Nat) : secondary d w w i i = 0 := by
  exact SecondaryCut.same_word_zero d hm w i

theorem coalesce [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (h₀ : 0 ≤ anchorWeight) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (c : V n → Nat) (hc : feasible rows c) :
    ∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧
      factCost d a h anchorWeight rows w (fun i => g (rows i)) ≤ factCost d a h anchorWeight rows w c := by
  exact SecondaryCut.coalesce d hm a h anchorWeight h₀ rows w hw c hc

theorem aggregated_value [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (rows : V n → List α) (w : V n → ℝ) (g : List α → Nat) :
    groupCost d a h anchorWeight rows w g = factCost d a h anchorWeight rows w (fun i => g (rows i)) := by
  exact SecondaryCut.aggregated_value d hm a h anchorWeight rows w g

theorem exact_type_search [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (anchorWeight : ℝ) (h₀ : 0 ≤ anchorWeight) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (U : ℝ) :
    (∃ c, feasible rows c ∧ factCost d a h anchorWeight rows w c ≤ U) ↔
    (∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧ groupCost d a h anchorWeight rows w g ≤ U) := by
  exact SecondaryCut.exact_type_search d hm a h anchorWeight h₀ rows w hw U

end SecondaryCutChallenge
