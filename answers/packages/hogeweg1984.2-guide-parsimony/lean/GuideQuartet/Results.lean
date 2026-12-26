module
public import GuideQuartet.Defs
public import GuideQuartet.Alignment
public import GuideQuartet.Competitors
public import GuideQuartet.OuterMerges
public noncomputable section
namespace GuideQuartet
open Finset
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def informative (f : Col) : ℕ :=
  ∑ h : Shape, if supports h f then 1 else 0

private theorem informative_eq :
    ∀ f : Col, informative f = if neutral f then 0 else 1 := by decide

private theorem informative_states :
    ∀ f : Col, ¬neutral f → states f = 2 := by decide

private theorem states_pos (f : Col) : 0 < states f :=
  Finset.card_pos.mpr ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_univ 0)⟩

theorem single_site (h : Shape) (f : Col) :
    siteCost h f = (if neutral f then states f - 1 else if supports h f then 1 else 2) := by
  -- Four-state recoding exhausts arbitrary substitutions on one quartet.
  fin_cases h <;> fin_cases f <;> decide

theorem parsimony_identity (w : Weights) (h : Shape) :
    lengthOn w h = neutralW w + 2 * signal w - supportW w h := by
  unfold lengthOn neutralW signal supportW
  rw [Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [single_site]
  have hc : (∑ t : Shape, if supports t f then w f else 0) = w f * informative f := by
    unfold informative
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp
  rw [hc, informative_eq]
  by_cases hn : neutral f
  · simp [hn, hn h]
  · by_cases hs : supports h f <;> simp [hn, hs] <;> ring

private def inSplit (h : Shape) (i j : Fin 4) : Prop :=
  ({i,j} : Finset (Fin 4)) = {order h 0, order h 1} ∨
  ({i,j} : Finset (Fin 4)) = {order h 2, order h 3}

private instance (h : Shape) (i j : Fin 4) : Decidable (inSplit h i j) := by
  unfold inSplit
  infer_instance

private theorem split_exists : ∀ i j : Fin 4, i ≠ j → ∃ h : Shape, inSplit h i j := by
  decide

private theorem inSplit_mismatch :
    ∀ (h : Shape) (i j : Fin 4) (f : Col), inSplit h i j → ¬neutral f →
      mismatch f i j = if supports h f then 0 else 1 := by
  intro h i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;> decide

private theorem pair_formula (w : Weights) (h : Shape) (i j : Fin 4)
    (hp : inSplit h i j) :
    pairDist w i j = nuisance w i j + (signal w - supportW w h) := by
  unfold pairDist nuisance signal supportW
  rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  have hc : (∑ t : Shape, if supports t f then w f else 0) = w f * informative f := by
    unfold informative
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp
  rw [hc, informative_eq]
  by_cases hn : neutral f
  · simp [hn, hn h]
  · rw [inSplit_mismatch h i j f hp hn]
    by_cases hs : supports h f <;> simp [hn, hs]

theorem distance_identity (w : Weights) (h : Shape) :
    minPair (pairDist w) h = minPair (nuisance w) h + signal w - supportW w h := by
  have h₁ : inSplit h (order h 0) (order h 1) := Or.inl rfl
  have h₂ : inSplit h (order h 2) (order h 3) := Or.inr rfl
  unfold minPair
  dsimp
  rw [pair_formula w h _ _ h₁, pair_formula w h _ _ h₂, min_add_add_right]
  ring

theorem parsimony_choice (w : Weights) (h : Shape) :
    optimal w h ↔ ∀ t, supportW w t ≤ supportW w h := by
  simp only [optimal, parsimony_identity]
  constructor <;> intro a t <;> specialize a t <;> linarith

theorem linkage_choice (w : Weights) (h : Shape) :
    guided w h ↔ ∀ t, supportW w t - minPair (nuisance w) t ≤
      supportW w h - minPair (nuisance w) h := by
  simp only [guided, distance_identity]
  constructor <;> intro a t <;> specialize a t <;> linarith

private def pairMismatches (t : Shape) (f : Col) : ℕ :=
  mismatch f (order t 0) (order t 1) + mismatch f (order t 2) (order t 3)

private def nuisanceTwo (w : Weights) (t : Shape) : ℚ :=
  nuisance w (order t 0) (order t 1) + nuisance w (order t 2) (order t 3)

private theorem nuisanceTwo_sum (w : Weights) (t : Shape) :
    nuisanceTwo w t = ∑ f : Col, if neutral f then w f * pairMismatches t f else 0 := by
  unfold nuisanceTwo nuisance
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hn : neutral f <;> simp [hn, pairMismatches, mul_add]

private theorem neutral_pair_bound :
    ∀ t : Shape, ∀ f : Col, neutral f → pairMismatches t f ≤ states f - 1 := by
  intro t
  fin_cases t <;> decide

private theorem nuisance_nonneg (w : Weights) (hw : ∀ f, 0 ≤ w f) (i j : Fin 4) :
    0 ≤ nuisance w i j := by
  apply sum_nonneg
  intro f _
  split_ifs
  · exact mul_nonneg (hw f) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem min_pair_witness (w : Weights) (g : Shape) :
    ∃ i j : Fin 4, inSplit g i j ∧ pairDist w i j = minPair (pairDist w) g := by
  unfold minPair
  dsimp
  rcases le_total (pairDist w (order g 0) (order g 1))
      (pairDist w (order g 2) (order g 3)) with h | h
  · exact ⟨_, _, Or.inl rfl, (min_eq_left h).symm⟩
  · exact ⟨_, _, Or.inr rfl, (min_eq_right h).symm⟩

theorem neutral_budget (w : Weights) (hw : ∀ f, 0 ≤ w f) (g t : Shape) (hg : guided w g) :
    2 * (supportW w t - supportW w g) ≤ neutralW w := by
  obtain ⟨i, j, hp, he⟩ := min_pair_witness w g
  have h0 := (he.le.trans (hg t)).trans (min_le_left
    (pairDist w (order t 0) (order t 1)) (pairDist w (order t 2) (order t 3)))
  have h1 := (he.le.trans (hg t)).trans (min_le_right
    (pairDist w (order t 0) (order t 1)) (pairDist w (order t 2) (order t 3)))
  rw [pair_formula w g i j hp, pair_formula w t _ _ (Or.inl rfl)] at h0
  rw [pair_formula w g i j hp, pair_formula w t _ _ (Or.inr rfl)] at h1
  have hnon := nuisance_nonneg w hw i j
  have hbudget : nuisanceTwo w t ≤ neutralW w := by
    rw [nuisanceTwo_sum, neutralW]
    apply sum_le_sum
    intro f _
    by_cases hn : neutral f
    · simp only [hn, ite_true]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast neutral_pair_bound t f hn) (hw f)
    · simp [hn]
  unfold nuisanceTwo at hbudget
  linarith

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

private theorem column_sum (a : List Col) (value : Col → ℚ) :
    (∑ f : Col, counts a f * value f) = (a.map value).sum := by
  rw [Finset.sum_list_map_count]
  simp only [counts, nsmul_eq_mul]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f _ hf
  rw [List.count_eq_zero.mpr (by simpa using hf)]
  simp

theorem length_counts (a : List Col) (h : Shape) :
    lengthOn (counts a) h = (a.map fun f => (siteCost h f : ℚ)).sum :=
  column_sum a _

theorem distance_counts (a : List Col) (i j : Fin 4) :
    pairDist (counts a) i j = (a.map fun f => (mismatch f i j : ℚ)).sum :=
  column_sum a _

private theorem cast_countP (a : List Col) (p : Col → Prop) [DecidablePred p] :
    (∑ f : Col, if p f then counts a f else 0) = (a.countP (fun f => decide (p f)) : ℚ) := by
  have equal : (∑ f : Col, if p f then counts a f else 0) =
      ∑ f : Col, counts a f * (if p f then 1 else 0) := by
    apply sum_congr rfl
    intro f _
    split_ifs <;> simp
  rw [equal, column_sum]
  clear equal
  induction a with
  | nil => simp
  | cons f a ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases hf : p f <;> simp [hf, add_comm]

private theorem distance_integer (a : List Col) (i j : Fin 4) :
    pairDist (counts a) i j = ((a.map (fun f => mismatch f i j)).sum : ℚ) := by
  rw [distance_counts, Nat.cast_list_sum, List.map_map]
  rfl

private theorem split_different :
    ∀ (g t : Shape) (i j : Fin 4), g ≠ t → inSplit g i j →
      order t 0 < order t 1 ∧ order t 2 < order t 3 ∧
        (order t 0, order t 1) ≠ (i,j) ∧ (order t 2, order t 3) ≠ (i,j) := by
  decide

private theorem site_width :
    ∀ t : Shape, ∀ f : Col,
      (if neutral f then pairMismatches t f else 0) + 2 * (if supports t f then 1 else 0) ≤
        2 * (if 1 < states f then 1 else 0) ∧
      (states f ≤ 2 →
        (if neutral f then pairMismatches t f else 0) + (if supports t f then 1 else 0) ≤
          (if 1 < states f then 1 else 0)) := by
  intro t
  fin_cases t <;> decide

private theorem multiplicity_width (a : List Col) (t : Shape) :
    nuisanceTwo (counts a) t + 2 * supportW (counts a) t ≤ 2 * variableSites a ∧
      ((∀ f ∈ a, states f ≤ 2) →
        nuisanceTwo (counts a) t + supportW (counts a) t ≤ variableSites a) := by
  have hvar := cast_countP a (fun f => 1 < states f)
  have hcoeff (B : ℕ) (hb : ∀ f ∈ a,
      (if neutral f then pairMismatches t f else 0) + B * (if supports t f then 1 else 0) ≤
        B * (if 1 < states f then 1 else 0)) :
      nuisanceTwo (counts a) t + B * supportW (counts a) t ≤ B * variableSites a := by
    unfold variableSites
    rw [nuisanceTwo_sum, supportW, ← hvar, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro f _
    by_cases hf : f ∈ a
    · have hq : ((if neutral f then pairMismatches t f else 0 : ℕ) : ℚ) +
          (B : ℚ) * (if supports t f then 1 else 0) ≤
          (B : ℚ) * (if 1 < states f then 1 else 0) := by
        exact_mod_cast hb f hf
      have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ counts a f by
        unfold counts
        positivity)
      by_cases hn : neutral f <;> by_cases ht : supports t f <;>
        by_cases hv : 1 < states f <;> simp [hn, ht, hv] at hm ⊢ <;> linarith
    · have hz : counts a f = 0 := by simp [counts, List.count_eq_zero.mpr hf]
      simp [hz]
  refine ⟨by simpa using hcoeff 2 (fun f _ => (site_width t f).1), ?_⟩
  intro h
  simpa using hcoeff 1 (fun f hf => by simpa using (site_width t f).2 (h f hf))

theorem minimum_width (a : List Col) (g : Shape) (hg : uniquePair (counts a) g)
    (wrong : ¬optimal (counts a) g) :
    3 ≤ variableSites a ∧ ((∀ f ∈ a, states f ≤ 2) → 5 ≤ variableSites a) := by
  rw [parsimony_choice] at wrong
  push Not at wrong
  obtain ⟨t, ht⟩ := wrong
  have hne : g ≠ t := by rintro rfl; exact (lt_irrefl _ ht)
  have hstrict : supportW (counts a) g + 1 ≤ supportW (counts a) t := by
    unfold supportW at ht ⊢
    rw [cast_countP, cast_countP] at ht ⊢
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast ht) :
      a.countP (fun f => decide (supports g f)) + 1 ≤ a.countP (fun f => decide (supports t f)))
  obtain ⟨i, j, _, hp, hm⟩ := hg
  obtain ⟨ord0, ord1, hd0, hd1⟩ := split_different g t i j hne hp
  have step (x y : Fin 4) (hxy : x < y) (hd : (x,y) ≠ (i,j)) :
      pairDist (counts a) i j + 1 ≤ pairDist (counts a) x y := by
    have h := hm x y hxy hd
    rw [distance_integer, distance_integer] at h ⊢
    exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast h) :
      (a.map fun f => mismatch f i j).sum + 1 ≤ (a.map fun f => mismatch f x y).sum)
  have h0 := step _ _ ord0 hd0
  have h1 := step _ _ ord1 hd1
  rw [pair_formula _ g i j hp, pair_formula _ t _ _ (Or.inl rfl)] at h0
  rw [pair_formula _ g i j hp, pair_formula _ t _ _ (Or.inr rfl)] at h1
  have hw (f : Col) : 0 ≤ counts a f := Nat.cast_nonneg _
  have hnon := nuisance_nonneg (counts a) hw i j
  have hs := weight_nonneg (counts a) hw g
  have width := multiplicity_width a t
  refine ⟨?_, fun hb => ?_⟩
  · have bd := width.1
    unfold nuisanceTwo at bd
    exact_mod_cast (show (3 : ℚ) ≤ variableSites a by linarith)
  · have bd := width.2 hb
    unfold nuisanceTwo at bd
    exact_mod_cast (show (5 : ℚ) ≤ variableSites a by linarith)

theorem three_column_example :
    let w := counts threeSites
    uniquePair w 1 ∧ lengthOn w 0 = 5 ∧ lengthOn w 1 = 6 ∧ lengthOn w 2 = 6 := by
  dsimp
  constructor
  · refine ⟨0, 2, by decide, Or.inl (by decide), ?_⟩
    intro i j hij hne
    fin_cases i <;> fin_cases j <;> simp_all [distance_counts, threeSites, mismatch, change]
  · rw [length_counts, length_counts, length_counts]
    have hc : ∀ h : Shape,
        siteCost h ![0,0,1,1] = (if h = 0 then 1 else 2) ∧
        siteCost h ![0,1,0,2] = 2 := by decide
    norm_num [threeSites, (hc 0).1, (hc 0).2, (hc 1).1, (hc 1).2,
      (hc 2).1, (hc 2).2]

private theorem family_cost (k b : ℕ) (h : Shape) :
    lengthOn (counts (family k b)) h = 2 * b + (if h = 0 then 1 else 2) * k := by
  have hc : ∀ h : Shape,
      siteCost h ![1,1,0,0] = (if h = 0 then 1 else 2) ∧
      siteCost h ![0,1,0,0] = 1 ∧ siteCost h ![0,0,0,1] = 1 := by decide
  rw [length_counts]
  simp [family, (hc h).1, (hc h).2.1, (hc h).2.2, List.map_replicate]
  split_ifs <;> norm_num <;> ring

theorem family_scores (k b : ℕ) :
    let w := counts (family k b)
    lengthOn w 0 = (2*b+k : ℕ) ∧ lengthOn w 1 = (2*b+2*k : ℕ) ∧
    minPair (pairDist w) 0 = b ∧ minPair (pairDist w) 1 = k ∧
    minPair (pairDist w) 2 = (b+k : ℕ) := by
  dsimp
  rw [family_cost, family_cost]
  norm_num [minPair, distance_counts, family, order,
    mismatch, change, List.map_replicate, Nat.cast_add, Nat.cast_mul]
  ring

theorem strict_family (k : ℕ) (hk : 0 < k) :
    let w := counts (family k (k+1))
    uniquePair w 1 ∧ guided w 1 ∧ optimal w 0 ∧
      lengthOn w 1 = (4*k+2 : ℕ) ∧ lengthOn w 0 = (3*k+2 : ℕ) := by
  dsimp
  have hkq : 0 < (k : ℚ) := by exact_mod_cast hk
  have scores := family_scores k (k+1)
  dsimp at scores
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 2, by decide, Or.inl (by decide), ?_⟩
    intro i j hij hne
    fin_cases i <;> fin_cases j <;>
      norm_num [distance_counts, family, mismatch, change, List.map_replicate] at * <;>
      linarith
  · intro t
    fin_cases t <;> simp_all <;> linarith
  · intro t
    rw [family_cost, family_cost]
    norm_num
    split_ifs <;> linarith
  · rw [family_cost]
    push_cast
    norm_num
    ring
  · rw [family_cost]
    push_cast
    norm_num
    ring

theorem exact_constant (k : ℕ) (hk : 0 < k) :
    let w := counts (family k k)
    guided w 1 ∧ optimal w 0 ∧ 3 * lengthOn w 1 = 4 * lengthOn w 0 := by
  have e := family_scores k k
  have hkq : 0 ≤ (k : ℚ) := by positivity
  dsimp at e ⊢
  obtain ⟨e0,e1,d0,d1,d2⟩ := e
  refine ⟨?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> simp_all
  · intro t
    rw [family_cost, family_cost]
    norm_num
    split_ifs <;> linarith
  · rw [e0,e1]
    push_cast
    ring

theorem site_weight (f : Col) (h : Shape) :
    (states f : ℚ) / ((siteCost h f : ℚ)+1) =
      (if neutral f ∨ supports h f then 1 else 2/3) := by
  rw [single_site]
  by_cases hn : neutral f
  · rw [if_pos hn, if_pos (Or.inl hn),
        Nat.cast_sub (states_pos f)]
    rw [Nat.cast_one, sub_add_cancel]
    exact div_self (ne_of_gt (by exact_mod_cast states_pos f))
  · rw [if_neg hn, informative_states f hn]
    by_cases hs : supports h f <;> norm_num [hn, hs]

private theorem update_value (w : Weights) (g : Shape) (f : Col) :
    update w g f = w f * (if neutral f ∨ supports g f then 1 else 2/3) := by
  rw [update, mul_div_assoc, site_weight]

private theorem update_nuisance (w : Weights) (g : Shape) :
    nuisance (update w g) = nuisance w := by
  funext i j
  unfold nuisance
  apply sum_congr rfl
  intro f _
  by_cases hn : neutral f <;> simp [update_value, hn]

private theorem update_support_guide (w : Weights) (g : Shape) :
    supportW (update w g) g = supportW w g := by
  unfold supportW
  apply sum_congr rfl
  intro f _
  by_cases hg : supports g f <;> simp [update_value, hg]

private theorem update_support_le (w : Weights) (hw : ∀ f, 0 ≤ w f) (g t : Shape) :
    supportW (update w g) t ≤ supportW w t := by
  unfold supportW
  apply sum_le_sum
  intro f _
  by_cases ht : supports t f
  · simp only [ht, ite_true, update_value]
    split_ifs <;> linarith [hw f]
  · simp [ht]

theorem weighting_stability (w : Weights) (hw : ∀ f, 0 ≤ w f) (g : Shape) (hg : guided w g) :
    guided (update w g) g := by
  rw [linkage_choice] at hg ⊢
  rw [update_nuisance, update_support_guide]
  intro t
  linarith [hg t, update_support_le w hw g t]

theorem weighting_pair_priority (w : Weights) (hw : ∀ f, 0 ≤ w f) (g : Shape)
    (a b : Fin 4) (hp : ({a,b} : Finset (Fin 4)) = {order g 0,order g 1} ∨
                          ({a,b} : Finset (Fin 4)) = {order g 2,order g 3})
    (hmin : ∀ i j : Fin 4, i ≠ j → pairDist w a b ≤ pairDist w i j) :
    (∀ i j : Fin 4, i ≠ j → pairDist (update w g) a b ≤ pairDist (update w g) i j) ∧
    (∀ i j : Fin 4, i ≠ j → pairDist w a b < pairDist w i j →
      pairDist (update w g) a b < pairDist (update w g) i j) := by
  have before (i j : Fin 4) (hne : i ≠ j) :
      pairDist w i j + (signal (update w g) - signal w) ≤ pairDist (update w g) i j := by
    obtain ⟨t, ht⟩ := split_exists i j hne
    rw [pair_formula w t i j ht, pair_formula (update w g) t i j ht, update_nuisance]
    linarith [update_support_le w hw g t]
  have exact_guide : pairDist (update w g) a b =
      pairDist w a b + (signal (update w g) - signal w) := by
    rw [pair_formula (update w g) g a b hp, pair_formula w g a b hp,
      update_nuisance, update_support_guide]
    ring
  constructor
  · intro i j hne
    rw [exact_guide]
    linarith [before i j hne, hmin i j hne]
  · intro i j hne hlt
    rw [exact_guide]
    linarith [before i j hne]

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
  obtain ⟨h₁, h₂⟩ := wrongGuide_runs m k hm
  refine ⟨wrongGuide m, h₁, h₂, ?_, competing_guides m k hm hk⟩
  refine ⟨balancedGuide m (fun _ => 0),
    wellFormed_combineGroups _ (fun g => leaves_balancedGroup g _) (fun g => wellFormed_balancedGroup g _) m,
    leaves_combineGroups _ (fun g => leaves_balancedGroup g _) m hm, ?_, ?_⟩
  · rw [wrongGuide_length, balancedGuide_length]
    simp
  · intro t _ ht
    exact balancedGuide_optimal m k t ht

end GuideQuartet
