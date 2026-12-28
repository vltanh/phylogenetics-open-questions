import TwoSiteVertices.TreeDefs
import TwoSiteVertices.PowerSums
import TwoSiteVertices.Counting

namespace TwoSiteVertices

lemma edge_indices {n : ℕ} (e : Edge n) :
    e.1.1.val ≤ n - 2 ∧ 1 ≤ e.1.2.val ∧ e.1.2.val ≤ n - 1 := by
  have he : e.1.1.val < e.1.2.val := e.2
  have hn := e.1.2.is_lt
  omega

lemma five_power_injective : Function.Injective (fun j : ℕ => 5 ^ j) :=
  (pow_right_strictMono₀ (by norm_num : 1 < (5 : ℕ))).injective

lemma height_scale_pos (n : ℕ) : 0 < heightScale n := by
  unfold heightScale
  positivity

lemma forward_height_small {n : ℕ} (e : Edge n) : 5 ^ e.1.2.val < 5 ^ n :=
  (pow_right_strictMono₀ (by norm_num : 1 < (5 : ℕ))) e.1.2.is_lt

lemma forward_height_below_scale {n : ℕ} (e : Edge n) :
    5 ^ e.1.2.val < heightScale n := by
  have h := forward_height_small e
  have hp : 0 < (5 : ℕ) ^ n := by positivity
  unfold heightScale
  omega

@[simp] theorem tree_difference_first (n : ℕ) (hn : 3 ≤ n) :
    treeDifference n (firstEdge n hn) =
      (heightScale n * 5 ^ (n - 1) : ℕ) - (5 : ℝ) := by
  simp [treeDifference, firstEdge, reverseTree, forwardTree]

@[simp] theorem tree_difference_last (n : ℕ) (hn : 3 ≤ n) :
    treeDifference n (lastEdge n hn) =
      (heightScale n * 5 : ℕ) - (5 ^ (n - 1) : ℕ) := by
  have hexp : n - 1 - (n - 2) = 1 := by omega
  simp [treeDifference, lastEdge, reverseTree, forwardTree, hexp]

/-- The input distances have strictly positive branch heights on opposite
fully resolved caterpillars. -/
theorem caterpillar_inputs (n : ℕ) :
    IsForwardCaterpillar n (forwardTree n) ∧
      IsReverseCaterpillar n (reverseTree n) := by
  constructor
  · constructor
    · intro e
      dsimp [forwardTree]
      positivity
    · intro i j k hij hjk
      constructor
      · dsimp [forwardTree]
        exact_mod_cast (pow_right_strictMono₀ (by norm_num : 1 < (5 : ℕ)) hjk)
      · rfl
  · constructor
    · intro e
      dsimp [reverseTree]
      exact_mod_cast Nat.mul_pos (height_scale_pos n) (by positivity : 0 < (5 : ℕ) ^ _)
    · intro i j k hij hjk
      constructor
      · have hi : i.val < j.val := hij
        have hj : j.val < k.val := hjk
        have hkn := k.is_lt
        have hexp : n - 1 - j.val < n - 1 - i.val := by omega
        have hp := pow_right_strictMono₀ (by norm_num : 1 < (5 : ℕ)) hexp
        dsimp [reverseTree]
        exact_mod_cast Nat.mul_lt_mul_of_pos_left hp (height_scale_pos n)
      · rfl

lemma forward_caterpillar_ultrametric {n : ℕ} {u : Edge n → ℝ}
    (hu : IsForwardCaterpillar n u) : IsUltrametric n u := by
  intro i j k hij hjk
  obtain ⟨hlt, heq⟩ := hu.2 i j k hij hjk
  dsimp
  refine ⟨le_trans hlt.le (le_max_left _ _), ?_, ?_⟩
  · rw [heq]
    exact le_max_right _ _
  · rw [← heq]
    exact le_max_right _ _

lemma reverse_caterpillar_ultrametric {n : ℕ} {u : Edge n → ℝ}
    (hu : IsReverseCaterpillar n u) : IsUltrametric n u := by
  intro i j k hij hjk
  obtain ⟨hlt, heq⟩ := hu.2 i j k hij hjk
  dsimp
  refine ⟨?_, ?_, le_trans hlt.le (le_max_left _ _)⟩
  · rw [heq]
    exact le_max_left _ _
  · rw [← heq]
    exact le_max_left _ _

theorem caterpillar_ultrametrics (n : ℕ) :
    IsUltrametric n (forwardTree n) ∧ IsUltrametric n (reverseTree n) := by
  obtain ⟨hu, hv⟩ := caterpillar_inputs n
  exact ⟨forward_caterpillar_ultrametric hu, reverse_caterpillar_ultrametric hv⟩

theorem tree_difference_injective (n : ℕ) : Function.Injective (treeDifference n) := by
  intro e f he
  have hnat : heightScale n * 5 ^ (n - 1 - e.1.1.val) + 5 ^ f.1.2.val =
      heightScale n * 5 ^ (n - 1 - f.1.1.val) + 5 ^ e.1.2.val := by
    have hre : ((heightScale n * 5 ^ (n - 1 - e.1.1.val) + 5 ^ f.1.2.val : ℕ) : ℝ) =
        ((heightScale n * 5 ^ (n - 1 - f.1.1.val) + 5 ^ e.1.2.val : ℕ) : ℝ) := by
      simp only [Nat.cast_add]
      dsimp [treeDifference, reverseTree, forwardTree] at he
      linarith
    exact_mod_cast hre
  obtain ⟨ha, hb⟩ := scaled_sum_separation (height_scale_pos n)
    (forward_height_below_scale f) (forward_height_below_scale e) hnat
  have hj := five_power_injective ha
  have hi := five_power_injective hb
  have hei := (edge_indices e).1
  have hfi := (edge_indices f).1
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    omega

theorem tree_difference_bounds (n : ℕ) (hn : 3 ≤ n) (e : Edge n) :
    treeDifference n (lastEdge n hn) ≤ treeDifference n e ∧
      treeDifference n e ≤ treeDifference n (firstEdge n hn) := by
  obtain ⟨hi, hj₀, hj₁⟩ := edge_indices e
  have hbe₀ : 1 ≤ n - 1 - e.1.1.val := by omega
  have hbe₁ : n - 1 - e.1.1.val ≤ n - 1 := Nat.sub_le _ _
  have ha₀ : (5 : ℕ) ≤ 5 ^ e.1.2.val := by
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ)) hj₀
  have ha₁ := pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ)) hj₁
  have hb₀ : heightScale n * 5 ≤ heightScale n * 5 ^ (n - 1 - e.1.1.val) := by
    apply Nat.mul_le_mul_left
    simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ)) hbe₀
  have hb₁ : heightScale n * 5 ^ (n - 1 - e.1.1.val) ≤ heightScale n * 5 ^ (n - 1) :=
    Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by norm_num : 1 ≤ (5 : ℕ)) hbe₁)
  have ra₀ : (5 : ℝ) ≤ (5 ^ e.1.2.val : ℕ) := by exact_mod_cast ha₀
  have ra₁ : ((5 ^ e.1.2.val : ℕ) : ℝ) ≤ (5 ^ (n - 1) : ℕ) := by exact_mod_cast ha₁
  have rb₀ : ((heightScale n * 5 : ℕ) : ℝ) ≤
      (heightScale n * 5 ^ (n - 1 - e.1.1.val) : ℕ) := by exact_mod_cast hb₀
  have rb₁ : ((heightScale n * 5 ^ (n - 1 - e.1.1.val) : ℕ) : ℝ) ≤
      (heightScale n * 5 ^ (n - 1) : ℕ) := by exact_mod_cast hb₁
  rw [tree_difference_last, tree_difference_first]
  dsimp [treeDifference, reverseTree, forwardTree]
  constructor <;> linarith

theorem tree_endpoints_distinct (n : ℕ) (hn : 3 ≤ n) :
    lastEdge n hn ≠ firstEdge n hn := by
  intro he
  have hi := congrArg (fun e : Edge n => e.1.1.val) he
  change n - 2 = 0 at hi
  omega

theorem tree_width_positive (n : ℕ) (hn : 3 ≤ n) : 0 < treeWidth n hn := by
  have hle := (tree_difference_bounds n hn (firstEdge n hn)).1
  have hne : treeDifference n (lastEdge n hn) ≠ treeDifference n (firstEdge n hn) :=
    fun he => tree_endpoints_distinct n hn (tree_difference_injective n he)
  exact sub_pos.mpr (lt_of_le_of_ne hle hne)

/-- The only complementary pair of coordinate differences is the pair of
global extrema, in either order. This is the key phylogenetic realization. -/
theorem tree_complementary_pair (n : ℕ) (hn : 3 ≤ n) (e f : Edge n)
    (he : treeDifference n e + treeDifference n f =
      treeDifference n (lastEdge n hn) + treeDifference n (firstEdge n hn)) :
    (e = lastEdge n hn ∧ f = firstEdge n hn) ∨
      (e = firstEdge n hn ∧ f = lastEdge n hn) := by
  obtain ⟨hei, hej₀, hej₁⟩ := edge_indices e
  obtain ⟨hfi, hfj₀, hfj₁⟩ := edge_indices f
  have hEi : e.1.1.val < e.1.2.val := e.2
  have hFi : f.1.1.val < f.1.2.val := f.2
  have hAe := forward_height_small e
  have hAf := forward_height_small f
  have hAmax : (5 : ℕ) ^ (n - 1) < 5 ^ n :=
    (pow_right_strictMono₀ (by norm_num : 1 < (5 : ℕ))) (by omega)
  have hAmin : (5 : ℕ) < 5 ^ n := by
    simpa using (pow_right_strictMono₀ (by norm_num : 1 < (5 : ℕ))) (show 1 < n by omega)
  have hp : 0 < (5 : ℕ) ^ n := by positivity
  have hsmall₁ : 5 + 5 ^ (n - 1) < heightScale n := by unfold heightScale; omega
  have hsmall₂ : 5 ^ e.1.2.val + 5 ^ f.1.2.val < heightScale n := by
    unfold heightScale
    omega
  have hnat : heightScale n * (5 ^ (n - 1 - e.1.1.val) + 5 ^ (n - 1 - f.1.1.val)) +
        (5 + 5 ^ (n - 1)) =
      heightScale n * (5 + 5 ^ (n - 1)) + (5 ^ e.1.2.val + 5 ^ f.1.2.val) := by
    have hre : ((heightScale n *
        (5 ^ (n - 1 - e.1.1.val) + 5 ^ (n - 1 - f.1.1.val)) + (5 + 5 ^ (n - 1)) : ℕ) : ℝ) =
        ((heightScale n * (5 + 5 ^ (n - 1)) + (5 ^ e.1.2.val + 5 ^ f.1.2.val) : ℕ) : ℝ) := by
      rw [tree_difference_last, tree_difference_first] at he
      dsimp [treeDifference, reverseTree, forwardTree] at he
      simp only [Nat.mul_add, Nat.cast_add, Nat.cast_ofNat]
      linarith
    exact_mod_cast hre
  obtain ⟨hA, hB⟩ := scaled_sum_separation (height_scale_pos n) hsmall₁ hsmall₂ hnat
  have hAj := endpoint_power_sum_unique (by norm_num : 3 ≤ (5 : ℕ))
    hej₀ hej₁ hfj₀ hfj₁ hA.symm
  have hBi := endpoint_power_sum_unique (by norm_num : 3 ≤ (5 : ℕ))
    (show 1 ≤ n - 1 - e.1.1.val by omega) (Nat.sub_le _ _)
    (show 1 ≤ n - 1 - f.1.1.val by omega) (Nat.sub_le _ _) hB
  have eq_first (g : Edge n) (hi : g.1.1.val = 0) (hj : g.1.2.val = 1) :
      g = firstEdge n hn := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  have eq_last (g : Edge n) (hi : g.1.1.val = n - 2) (hj : g.1.2.val = n - 1) :
      g = lastEdge n hn := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  rcases hAj with ⟨hej, hfj⟩ | ⟨hej, hfj⟩ <;>
    rcases hBi with ⟨hei', hfi'⟩ | ⟨hei', hfi'⟩
  · omega
  · exact Or.inr ⟨eq_first e (by omega) hej, eq_last f (by omega) hfj⟩
  · exact Or.inl ⟨eq_last e (by omega) hej, eq_first f (by omega) hfj⟩
  · omega

theorem tree_levels_interior (n : ℕ) (hn : 3 ≤ n) :
    interiorLevels (treeLevels n hn) (treeWidth n hn) := by
  intro e
  obtain ⟨hlo, hhi⟩ := tree_difference_bounds n hn e.1
  have hnlo : treeDifference n e.1 ≠ treeDifference n (lastEdge n hn) :=
    fun he => e.2.1 (tree_difference_injective n he)
  have hnhi : treeDifference n e.1 ≠ treeDifference n (firstEdge n hn) :=
    fun he => e.2.2 (tree_difference_injective n he)
  have hltlo := lt_of_le_of_ne hlo hnlo.symm
  have hlthi := lt_of_le_of_ne hhi hnhi
  dsimp [treeLevels, treeWidth]
  constructor <;> linarith

theorem tree_levels_separated (n : ℕ) (hn : 3 ≤ n) :
    separatedLevels (treeLevels n hn) (treeWidth n hn) := by
  intro e f hef
  constructor
  · intro h
    have heq : treeDifference n e.1 = treeDifference n f.1 := by
      dsimp [treeLevels] at h
      linarith
    exact hef (Subtype.ext (tree_difference_injective n heq))
  · intro h
    have heq : treeDifference n e.1 + treeDifference n f.1 =
        treeDifference n (lastEdge n hn) + treeDifference n (firstEdge n hn) := by
      dsimp [treeLevels, treeWidth] at h
      linarith
    rcases tree_complementary_pair n hn e.1 f.1 heq with hpair | hpair
    · exact e.2.1 hpair.1
    · exact e.2.2 hpair.1

theorem edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simp [Edge, Fintype.card_subtype, Fintype.card_product_filter_lt]

theorem middle_edge_card (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (MiddleEdge n hn) = n.choose 2 - 2 := by
  classical
  have hne := tree_endpoints_distinct n hn
  rw [Fintype.card_subtype]
  have hf : Finset.univ.filter (fun e : Edge n =>
      e ≠ lastEdge n hn ∧ e ≠ firstEdge n hn) =
      (Finset.univ.erase (lastEdge n hn)).erase (firstEdge n hn) := by
    ext e
    simp [and_comm]
  rw [hf, Finset.card_erase_of_mem (by simp [Ne.symm hne]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, edge_card]
  omega

/-- The exact sharp ordinary-vertex count is attained by two genuine binary
input trees on every number n ≥ 3 of taxa, after the proved metric reduction. -/
theorem caterpillar_vertex_count (n : ℕ) (hn : 3 ≤ n) :
    (vertexList (treeLevels n hn) (treeWidth n hn)).card =
      (n.choose 2 - 2) * 2 ^ (n.choose 2 - 2) + 2 := by
  rw [vertex_count_separated (tree_width_positive n hn)
    (tree_levels_interior n hn) (tree_levels_separated n hn), middle_edge_card]

end TwoSiteVertices
