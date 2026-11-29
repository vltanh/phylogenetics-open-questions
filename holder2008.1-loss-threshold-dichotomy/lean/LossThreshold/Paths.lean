import LossThreshold.Defs

namespace LossThreshold

theorem bits_le_one (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    bit a + bit b ≤ 1 := by
  cases a <;> cases b <;> simp_all [bit]

theorem ones_cons (b : Bool) (s : List Bool) :
    ones (b :: s) = bit b + ones s := by
  cases b <;> simp [ones, bit, List.count_cons]

/-- Pair consecutive internal vertices of the odd path. -/
theorem path_internal_bound (l : ℕ) (a b : Bool) (s : List Bool)
    (hlen : s.length = 2*l) (hpath : pathOK a s b) : ones s ≤ l := by
  induction l generalizing a b s with
  | zero =>
    have hs : s = [] := List.length_eq_zero.mp (by simpa using hlen)
    simp [hs, ones]
  | succ l ih =>
    cases s with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil => simp at hlen; omega
      | cons d ds =>
        have hlen' : ds.length = 2*l := by simp at hlen; omega
        have hc : ¬ (c = true ∧ d = true) := hpath.2.1
        have hr : pathOK d ds b := hpath.2.2
        have hi := ih d b ds hlen' hr
        have hp := bits_le_one c d hc
        simp only [ones_cons]
        omega

/-- Pair the left endpoint with the first internal vertex, and so on. -/
theorem path_endpoint_bound (l : ℕ) (a b : Bool) (s : List Bool)
    (hlen : s.length = 2*l) (hpath : pathOK a s b) :
    ones s + bit a + bit b ≤ l+1 := by
  induction l generalizing a b s with
  | zero =>
    have hs : s = [] := List.length_eq_zero.mp (by simpa using hlen)
    subst s
    simpa [ones] using bits_le_one a b hpath
  | succ l ih =>
    cases s with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil => simp at hlen; omega
      | cons d ds =>
        have hlen' : ds.length = 2*l := by simp at hlen; omega
        have hp := bits_le_one a c hpath.1
        have hi := ih d b ds hlen' hpath.2.2
        simp only [ones_cons]
        omega

/-- The endpoint penalty is one exactly when both endpoints are selected. -/
theorem odd_path_bound (l : ℕ) (a b : Bool) (s : List Bool)
    (hlen : s.length = 2*l) (hpath : pathOK a s b) :
    ones s + (if a = true ∧ b = true then 1 else 0) ≤ l := by
  have hi := path_internal_bound l a b s hlen hpath
  have he := path_endpoint_bound l a b s hlen hpath
  cases a <;> cases b <;> simp_all [bit] <;> omega

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cleaned_subset (S : Finset V) : cleaned G S ⊆ S :=
  Finset.sdiff_subset

theorem cleaned_independent (S : Finset V) : Independent G (cleaned G S) := by
  intro v hv w hw hne he
  have hvS := (Finset.mem_sdiff.mp hv).1
  have hwS := (Finset.mem_sdiff.mp hw).1
  have hmem : (v,w) ∈ internalEdges G S := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvS,hwS⟩,he⟩
  exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨(v,w),hmem,rfl⟩)

theorem cleanup_card_bound (S : Finset V) :
    S.card ≤ (cleaned G S).card + (internalEdges G S).card := by
  have hs : S ⊆ cleaned G S ∪ (internalEdges G S).image Prod.fst := by
    intro v hv
    by_cases he : v ∈ (internalEdges G S).image Prod.fst
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,he⟩)
  calc
    S.card ≤ (cleaned G S ∪ (internalEdges G S).image Prod.fst).card :=
      Finset.card_le_card hs
    _ ≤ (cleaned G S).card + ((internalEdges G S).image Prod.fst).card :=
      Finset.card_union_le _ _
    _ ≤ (cleaned G S).card + (internalEdges G S).card := by
      exact Nat.add_le_add_left (Finset.card_image_le) _

theorem independent_internal_empty (S : Finset V) (hS : Independent G S) :
    internalEdges G S = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨⟨hv,hw⟩,hadj⟩ := (by simpa [internalEdges] using he :
    (e.1 ∈ S ∧ e.2 ∈ S) ∧ G.Adj e.1 e.2)
  exact hS e.1 hv e.2 hw hadj.ne hadj

/-- The doubled odd subdivision has penalty equal to the ordered edge count. -/
theorem doubled_path_score_bound (base : ℕ) (S : Finset V) :
    penalizedScore G base S ≤ (base : ℤ) + (cleaned G S).card := by
  have h := cleanup_card_bound G S
  have hz : (S.card : ℤ) ≤ (cleaned G S).card + (internalEdges G S).card := by
    exact_mod_cast h
  unfold penalizedScore
  omega

/-- Maximizing the endpoint score is exactly maximum independent set. -/
theorem maximum_penalized_score (base : ℕ) (T : Finset V)
    (hT : Independent G T)
    (hmax : ∀ S, Independent G S → S.card ≤ T.card) :
    penalizedScore G base T = (base : ℤ) + T.card ∧
      ∀ S, penalizedScore G base S ≤ penalizedScore G base T := by
  have he : penalizedScore G base T = (base : ℤ) + T.card := by
    simp [penalizedScore, independent_internal_empty G T hT]
  refine ⟨he, ?_⟩
  intro S
  rw [he]
  have hc := hmax (cleaned G S) (cleaned_independent G S)
  have hcz : ((cleaned G S).card : ℤ) ≤ T.card := by exact_mod_cast hc
  exact le_trans (doubled_path_score_bound G base S) (by omega)

/-- Explicit constants for every rational threshold a/b below one half. -/
theorem threshold_constants (a b : ℕ) (ha : 0 < a) (hab : 2*a < b) :
    (a : ℚ)/(b : ℚ) < (b : ℚ)/(2*(b : ℚ)+1) ∧
      (2 : ℚ)/(2*(b : ℚ)+1) < (a : ℚ)/(b : ℚ) := by
  have hb : 0 < b := by omega
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hgap : (2*(a : ℚ)+1) ≤ b := by exact_mod_cast hab
  constructor
  · apply (div_lt_div_iff₀ hbq (by positivity : (0 : ℚ) < 2*b+1)).mpr
    have hab' : (a : ℚ) < b := by linarith
    have hprod : (0 : ℚ) ≤ b*(b-(2*a+1)) :=
      mul_nonneg (le_of_lt hbq) (sub_nonneg.mpr hgap)
    nlinarith
  · apply (div_lt_div_iff₀ (by positivity : (0 : ℚ) < 2*b+1) hbq).mpr
    have hprod : (0 : ℚ) ≤ ((a : ℚ)-1)*(2*b+1) :=
      mul_nonneg (sub_nonneg.mpr haq) (by positivity)
    nlinarith

end LossThreshold
