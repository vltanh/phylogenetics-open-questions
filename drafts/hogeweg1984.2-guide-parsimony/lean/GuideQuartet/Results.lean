module
public import GuideQuartet.Defs
public noncomputable section
namespace GuideQuartet
open Finset
local attribute [instance] Classical.propDecidable

theorem single_site (h : Shape) (f : Col) :
    siteCost h f = (if neutral f then states f - 1 else if supports h f then 1 else 2) := by
  -- Four-state recoding exhausts arbitrary substitutions on one quartet.
  fin_cases h <;> fin_cases f <;> decide

theorem parsimony_identity (w : Weights) (h : Shape) :
    lengthOn w h = neutralW w + 2 * signal w - supportW w h := by
  -- Sum single_site; each informative column supports exactly one of the three shapes.
  sorry

theorem distance_identity (w : Weights) (h : Shape) :
    minPair (pairDist w) h = minPair (nuisance w) h + signal w - supportW w h := by
  -- The informative contribution is the same for the two within-split pairs.
  sorry

theorem parsimony_choice (w : Weights) (h : Shape) :
    optimal w h ↔ ∀ t, supportW w t ≤ supportW w h := by
  simp only [optimal, parsimony_identity]
  constructor <;> intro a t <;> specialize a t <;> linarith

theorem linkage_choice (w : Weights) (h : Shape) :
    guided w h ↔ ∀ t, supportW w t - minPair (nuisance w) t ≤
      supportW w h - minPair (nuisance w) h := by
  simp only [guided, distance_identity]
  constructor <;> intro a t <;> specialize a t <;> linarith

theorem neutral_budget (w : Weights) (hw : ∀ f, 0 ≤ w f) (g t : Shape) (hg : guided w g) :
    2 * (supportW w t - supportW w g) ≤ neutralW w := by
  -- Relabel a nearest pair as AC and the rival split as AB|CD. Adding the two
  -- distance inequalities costs at most one per singleton or two per other neutral site.
  sorry

theorem weight_nonneg (w : Weights) (hw : ∀ f, 0 ≤ w f) (h : Shape) : 0 ≤ supportW w h := by
  unfold supportW
  apply Finset.sum_nonneg
  intro f _
  split_ifs <;> simp [hw]

theorem quartet_ratio (w : Weights) (hw : ∀ f, 0 ≤ w f) (g t : Shape) (hg : guided w g) :
    3 * lengthOn w g ≤ 4 * lengthOn w t := by
  have budget := neutral_budget w hw g t hg
  have sum_le : supportW w t ≤ signal w := by
    exact Finset.single_le_sum (fun i _ => weight_nonneg w hw i) (Finset.mem_univ t)
  have pos := weight_nonneg w hw g
  rw [parsimony_identity, parsimony_identity]
  linarith

theorem minimum_width (a : List Col) (g : Shape) (hg : uniquePair (counts a) g)
    (wrong : ¬optimal (counts a) g) :
    3 ≤ variableSites a ∧ ((∀ f ∈ a, states f ≤ 2) → 5 ≤ variableSites a) := by
  -- The two strict distance inequalities save at least two integer units.
  -- Each neutral column offsets at most two units, and each binary neutral at most one.
  sorry

theorem length_counts (a : List Col) (h : Shape) :
    lengthOn (counts a) h = (a.map fun f => (siteCost h f : ℚ)).sum := by
  induction a with
  | nil => simp [lengthOn, counts]
  | cons f a ih =>
    classical
    simp only [lengthOn, counts] at ih ⊢
    simp [List.count_cons, ite_mul, add_mul, Finset.sum_add_distrib, ih, eq_comm]

theorem distance_counts (a : List Col) (i j : Fin 4) :
    pairDist (counts a) i j = (a.map fun f => (mismatch f i j : ℚ)).sum := by
  induction a with
  | nil => simp [pairDist, counts]
  | cons f a ih =>
    classical
    simp only [pairDist, counts] at ih ⊢
    simp [List.count_cons, ite_mul, add_mul, Finset.sum_add_distrib, ih, eq_comm]

theorem three_column_example :
    let w := counts threeSites
    uniquePair w 1 ∧ lengthOn w 0 = 5 ∧ lengthOn w 1 = 6 ∧ lengthOn w 2 = 6 := by
  dsimp
  constructor
  · refine ⟨0, 2, by decide, Or.inl (by decide), ?_⟩
    intro i j hij hne
    fin_cases i <;> fin_cases j <;> simp_all [distance_counts, threeSites, mismatch, change]
  · simp [length_counts, threeSites, single_site, neutral, supports, states, order]

theorem family_scores (k b : ℕ) :
    let w := counts (family k b)
    lengthOn w 0 = (2*b+k : ℕ) ∧ lengthOn w 1 = (2*b+2*k : ℕ) ∧
    minPair (pairDist w) 0 = b ∧ minPair (pairDist w) 1 = k ∧
    minPair (pairDist w) 2 = (b+k : ℕ) := by
  dsimp
  simp [length_counts, minPair, distance_counts, family, single_site, order, neutral,
    supports, states, mismatch, change, List.map_replicate, Nat.cast_add, Nat.cast_mul]
  all_goals try omega

theorem strict_family (k : ℕ) (hk : 0 < k) :
    let w := counts (family k (k+1))
    uniquePair w 1 ∧ guided w 1 ∧ optimal w 0 ∧
      lengthOn w 1 = (4*k+2 : ℕ) ∧ lengthOn w 0 = (3*k+2 : ℕ) := by
  -- AC is the unique closest pair, whereas AB|CD satisfies every nonconstant character.
  sorry

theorem exact_constant (k : ℕ) (hk : 0 < k) :
    let w := counts (family k k)
    guided w 1 ∧ optimal w 0 ∧ 3 * lengthOn w 1 = 4 * lengthOn w 0 := by
  have e := family_scores k k
  dsimp at e ⊢
  obtain ⟨e0,e1,d0,d1,d2⟩ := e
  refine ⟨?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> simp_all
  · intro t
    fin_cases t <;> simp_all [length_counts, family, single_site, neutral, supports, states, order]
  · rw [e0,e1]
    push_cast
    ring

theorem site_weight (f : Col) (h : Shape) :
    (states f : ℚ) / ((siteCost h f : ℚ)+1) =
      (if neutral f ∨ supports h f then 1 else 2/3) := by
  fin_cases h <;> fin_cases f <;> decide

theorem weighting_stability (w : Weights) (hw : ∀ f, 0 ≤ w f) (g : Shape) (hg : guided w g) :
    guided (update w g) g := by
  -- Neutral contributions do not change; each informative rival loses one third.
  sorry

theorem weighting_pair_priority (w : Weights) (hw : ∀ f, 0 ≤ w f) (g : Shape)
    (a b : Fin 4) (hp : ({a,b} : Finset (Fin 4)) = {order g 0,order g 1} ∨
                          ({a,b} : Finset (Fin 4)) = {order g 2,order g 3})
    (hmin : ∀ i j : Fin 4, i ≠ j → pairDist w a b ≤ pairDist w i j) :
    (∀ i j : Fin 4, i ≠ j → pairDist (update w g) a b ≤ pairDist (update w g) i j) ∧
    (∀ i j : Fin 4, i ≠ j → pairDist w a b < pairDist w i j →
      pairDist (update w g) a b < pairDist (update w g) i j) := by
  -- Compare individual pair priorities s_t-C_ij; strict losers stay strict losers.
  sorry

theorem guard_alignment (n : ℕ) (slots : Finset (Fin n)) (pay : Fin n → Fin n → ℚ)
    (hg : guarded slots pay) (mat : Matching n) (hgap : mat.pairs ≠ diagonal n)
    (penalty : ℚ) (hpenalty : 0 < penalty) :
    (∑ p ∈ mat.pairs, pay p.1 p.2) - penalty < ∑ i : Fin n, pay i i := by
  -- With more than |slots| omissions the match count is below the ungapped score.
  -- Otherwise |i-j| ≤ omissions, so every positive variable pairing is diagonal.
  sorry

theorem exponentially_many_better (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ g : Tree, runs m k none g ∧ runs m k (some g) g ∧
      (∃ optimum : Tree, wellFormed optimum ∧ leaves optimum = Finset.range (4*m) ∧
        groupLength m k g = groupLength m k optimum + m*k ∧
        ∀ t : Tree, wellFormed t → leaves t = Finset.range (4*m) →
          groupLength m k optimum ≤ groupLength m k t) ∧
      ∃ competitors : Finset Tree,
        competitors.card = 3^m - 2^m ∧ Set.InjOn key (competitors : Set Tree) ∧
        ∀ t ∈ competitors, wellFormed t ∧ leaves t = Finset.range (4*m) ∧
          groupLength m k t < groupLength m k g := by
  -- Use separated quartets. Every local choice beats the guide iff at least one of
  -- its m coordinates is the correct split. Compare canonical unrooted split systems.
  sorry

end GuideQuartet
