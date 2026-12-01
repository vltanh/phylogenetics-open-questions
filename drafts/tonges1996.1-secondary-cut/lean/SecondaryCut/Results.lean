module
public import SecondaryCut.Defs
public section
noncomputable section
namespace SecondaryCut
open Letter

theorem forced_excess (d : Option α → Option α → Nat) (x y : List α) (i j : Nat) :
    secondary d x y i j + edit d x y =
    edit d (x.take i) (y.take j) + edit d (x.drop i) (y.drop j) := by
  -- Concatenate optimal prefix and suffix scripts. Equivalently prove
  -- edit (a++b) (c++d') ≤ edit a c + edit b d' by induction on the
  -- first script, starting from the three choices in edit.
  sorry

theorem genuine_metric [DecidableEq ι] (near : ι → ι → Bool)
    (sym : ∀ u v, near u v = near v u) : IsMetricCost (metric near) := by
  -- All off-diagonal distances belong to {1,2}. If neither leg of a
  -- triangle is zero, their sum is at least two. Symmetry follows from sym.
  sorry

theorem anchor_values [DecidableEq ι] (near : ι → ι → Bool) (u : ι) (j : CutPos) :
    secondary (metric near) (anchor ι) (regular u) 2 j.val = guard j := by
  fin_cases j <;> simp [anchor,regular,metric,secondary,edit,guard,List.replicate_succ]

theorem edge_values [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = true) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = edgeTable i j := by
  fin_cases i <;> fin_cases j <;> simp [regular,metric,secondary,edit,edgeTable,huv,hnear]

theorem nonedge_zero [DecidableEq ι] (near : ι → ι → Bool) (u v : ι)
    (huv : u≠v) (hnear : near u v = false) (i j : CutPos) :
    secondary (metric near) (regular u) (regular v) i.val j.val = 0 := by
  fin_cases i <;> fin_cases j <;> simp [regular,metric,secondary,edit,huv,hnear]

theorem four_color (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    ∃ colors : V n → Fin 4, proper G colors := by
  -- Greedily color vertices in Fin order; each has at most three
  -- already-colored neighbors.
  sorry

theorem word_realizations (G : Graph n) (color : V n → Fin 4) (hg : canonical G)
    (hc : proper G color) (c : V n → CutPos) :
    weightedCost G color c = tableCost G c ∧ uniformCost G c = tableCost G c := by
  -- Apply anchor_values to unary terms and edge_values on G. The extra
  -- ordered nonedges in the all-unit sum vanish by nonedge_zero.
  sorry

theorem complementary (j : CutPos) : edgeTable 1 j + edgeTable 2 j = 1 := by
  fin_cases j <;> decide

theorem repair_step (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (c : V n → CutPos) (v : V n) :
    tableCost G (repairAt G v c) ≤ tableCost G c := by
  -- Upon moving from an endpoint, the old unary guard of one disappears.
  -- The two candidate incident sums add to degree(v) via complementary.
  -- Hence the smaller one is ≤1, irrespective of unrepaired neighbours.
  sorry

theorem repaired (G : Graph n) (hg : canonical G) (hd : subcubic G) (c : V n → CutPos) :
    repair G c = encode (decode G c) ∧ tableCost G (repair G c) ≤ tableCost G c := by
  -- Fold repair_step over the vertex list; previously repaired vertices
  -- stay internal since a step changes only its designated coordinate.
  sorry

theorem internal_value (G : Graph n) (b : V n → Bool) :
    tableCost G (encode b) + cutSize G b = G.card := by
  -- Partition the edges into equal- and opposite-shore endpoints. The
  -- restricted 2-by-2 edit table is exactly the equal-shore indicator.
  sorry

theorem optimum (G : Graph n) (hg : canonical G) (hd : subcubic G) :
    minCost (tableCost G) + maxCut G = G.card := by
  -- Encode a maximum cut for one inequality. Decode a minimizer using
  -- repaired for the reverse. All search spaces are nonempty and finite.
  sorry

theorem l_reduction (G : Graph n) (hg : canonical G) (hd : subcubic G)
    (color : V n → Fin 4) (hc : proper G color) (c : V n → CutPos) :
    let M := maxCut G
    let k := cutSize G (decode G c)
    minCost (weightedCost G color) ≤ M ∧ minCost (uniformCost G) ≤ M ∧
      M-k ≤ weightedCost G color c - minCost (weightedCost G color) ∧
      M-k ≤ uniformCost G c - minCost (uniformCost G) := by
  have he : weightedCost G color = tableCost G :=
    funext (fun z => (word_realizations G color hg hc z).1)
  have hu : uniformCost G = tableCost G :=
    funext (fun z => (word_realizations G color hg hc z).2)
  obtain ⟨hr,hl⟩ := repaired G hg hd c
  have hi := internal_value G (decode G c)
  have ho := optimum G hg hd
  have half : G.card ≤ 2 * maxCut G := by
    -- Average cut size over all Boolean assignments is exactly |E|/2.
    sorry
  dsimp
  rw [he,hu]
  rw [hr] at hl
  omega

theorem same_word_zero (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (w : List α) (i : Nat) : secondary d w w i i = 0 := by
  have self : ∀ u : List α, edit d u u=0 := by
    intro u
    induction u with
    | nil => simp [edit]
    | cons a u ih => simp [edit, (hm.1 (some a) (some a)).2 rfl,ih]
  simp [secondary,self]

theorem coalesce [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (λ₀ : ℝ) (h₀ : 0 ≤ λ₀) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (c : V n → Nat) (hc : feasible rows c) :
    ∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧
      factCost d a h λ₀ rows w (fun i => g (rows i)) ≤ factCost d a h λ₀ rows w c := by
  -- Process one word class at a time. Its exterior profile is w_i times
  -- a common function; choose the cheapest legal cut, using
  -- same_word_zero to remove all intra-class terms.
  sorry

theorem aggregated_value [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (λ₀ : ℝ) (rows : V n → List α) (w : V n → ℝ) (g : List α → Nat) :
    groupCost d a h λ₀ rows w g = factCost d a h λ₀ rows w (fun i => g (rows i)) := by
  -- Reindex the finite sum by words. Symmetry of edit under transposition
  -- gives the factor 1/2 for ordered pairs, including zero identical terms.
  sorry

theorem exact_type_search [DecidableEq α] (d : Option α → Option α → Nat) (hm : IsMetricCost d)
    (a : List α) (h : Nat) (λ₀ : ℝ) (h₀ : 0 ≤ λ₀) (rows : V n → List α)
    (w : V n → ℝ) (hw : ∀ i, 0 ≤ w i) (U : ℝ) :
    (∃ c, feasible rows c ∧ factCost d a h λ₀ rows w c ≤ U) ↔
    (∃ g : List α → Nat, (∀ t ∈ types rows, g t ≤ t.length) ∧ groupCost d a h λ₀ rows w g ≤ U) := by
  constructor
  · rintro ⟨c,hc,hU⟩
    obtain ⟨g,hg,hle⟩ := coalesce d hm a h λ₀ h₀ rows w hw c hc
    exact ⟨g,hg,(aggregated_value d hm a h λ₀ rows w g) ▸ hle.trans hU⟩
  · rintro ⟨g,hg,hU⟩
    rw [aggregated_value d hm a h λ₀ rows w g] at hU
    exact ⟨_,fun i => hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),hU⟩
end SecondaryCut
