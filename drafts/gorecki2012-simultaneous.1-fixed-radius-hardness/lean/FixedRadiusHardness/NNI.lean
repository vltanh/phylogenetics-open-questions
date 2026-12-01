import FixedRadiusHardness.Copies

namespace FixedRadiusHardness

variable {A : Type*} (d l : ℝ) (addr : A → Path)

theorem rootCost_quartet (a b c e : Tree A) (x : ℝ) :
    RootCost d l addr (.fork (.fork a b) (.fork c e)) x ↔
      x = cost d l addr (.fork (.fork a b) (.fork c e)) ∨
      RootCostWith d l addr a (.fork b (.fork c e)) x ∨
      RootCostWith d l addr b (.fork a (.fork c e)) x ∨
      RootCostWith d l addr c (.fork e (.fork a b)) x ∨
      RootCostWith d l addr e (.fork c (.fork a b)) x := by
  simp only [RootCost,RootCostWith,
    cost_fork_comm d l addr (.fork c e) (.fork a b)]
  tauto

theorem rootCostWith_match (t c c' : Tree A) (x B : ℝ)
    (hm : lca addr c' = lca addr c)
    (hc : |cost d l addr c' - cost d l addr c| ≤ B)
    (hx : RootCostWith d l addr t c x) :
    ∃ y, RootCostWith d l addr t c' y ∧ |y-x| ≤ B := by
  refine ⟨x+(cost d l addr c'-cost d l addr c), ?_, ?_⟩
  · exact (rootCostWith_shift d l addr t c c' _ x hm (by ring)).mpr hx
  · have he : x+(cost d l addr c'-cost d l addr c)-x =
        cost d l addr c'-cost d l addr c := by ring
    simpa only [he] using hc

theorem tree_local_bounds (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) (a b : Tree A) :
    0 ≤ «local» d l (lca addr a) (lca addr b) ∧
      «local» d l (lca addr a) (lca addr b) ≤ d+2*l*H :=
  local_bounds d l hd hl _ _ H (lca_length addr H ha a) (lca_length addr H ha b)

theorem three_cost_bounds (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) (a b c : Tree A) :
    cost d l addr a+cost d l addr b+cost d l addr c ≤ cost d l addr (.fork a (.fork b c)) ∧
    cost d l addr (.fork a (.fork b c)) ≤
      cost d l addr a+cost d l addr b+cost d l addr c+2*(d+2*l*H) := by
  have h₁ := tree_local_bounds d l addr hd hl H ha b c
  have h₂ := tree_local_bounds d l addr hd hl H ha a (.fork b c)
  simp only [cost]
  constructor <;> linarith

theorem quartet_cost_bounds (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) (a b c e : Tree A) :
    cost d l addr a+cost d l addr b+cost d l addr c+cost d l addr e ≤
      cost d l addr (.fork (.fork a b) (.fork c e)) ∧
    cost d l addr (.fork (.fork a b) (.fork c e)) ≤
      cost d l addr a+cost d l addr b+cost d l addr c+cost d l addr e+3*(d+2*l*H) := by
  have h₁ := tree_local_bounds d l addr hd hl H ha a b
  have h₂ := tree_local_bounds d l addr hd hl H ha c e
  have h₃ := tree_local_bounds d l addr hd hl H ha (.fork a b) (.fork c e)
  simp only [cost]
  constructor <;> linarith

/-- Every edge rooting before a quartet interchange has a matching edge
rooting after it. A central root changes three local contributions; roots
in a component change only the two contributions of its complement. -/
theorem quartet_root_match (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) (a b c e : Tree A) (x : ℝ)
    (hx : RootCost d l addr (.fork (.fork a b) (.fork c e)) x) :
    ∃ y, RootCost d l addr (.fork (.fork a c) (.fork b e)) y ∧
      |y-x| ≤ 3*(d+2*l*H) := by
  have hM : 0 ≤ d+2*l*H := by positivity
  rcases (rootCost_quartet d l addr a b c e x).mp hx with hx | hx | hx | hx | hx
  · refine ⟨cost d l addr (.fork (.fork a c) (.fork b e)),
      rootCost_here d l addr _, ?_⟩
    have h₁ := quartet_cost_bounds d l addr hd hl H ha a b c e
    have h₂ := quartet_cost_bounds d l addr hd hl H ha a c b e
    rw [hx]
    apply abs_le.mpr
    constructor <;> linarith
  · have hm : lca addr (.fork c (.fork b e)) = lca addr (.fork b (.fork c e)) := by
      exact lcp_left_comm _ _ _
    have h₁ := three_cost_bounds d l addr hd hl H ha b c e
    have h₂ := three_cost_bounds d l addr hd hl H ha c b e
    have hc : |cost d l addr (.fork c (.fork b e))-cost d l addr (.fork b (.fork c e))| ≤
        3*(d+2*l*H) := by apply abs_le.mpr; constructor <;> linarith
    obtain ⟨y,hy,hb⟩ := rootCostWith_match d l addr a _ _ x _ hm hc hx
    exact ⟨y,(rootCost_quartet d l addr a c b e y).mpr (Or.inr (Or.inl hy)),hb⟩
  · have hm : lca addr (.fork e (.fork a c)) = lca addr (.fork a (.fork c e)) := by
      exact (lcp_cycle _ _ _).symm
    have h₁ := three_cost_bounds d l addr hd hl H ha a c e
    have h₂ := three_cost_bounds d l addr hd hl H ha e a c
    have hc : |cost d l addr (.fork e (.fork a c))-cost d l addr (.fork a (.fork c e))| ≤
        3*(d+2*l*H) := by apply abs_le.mpr; constructor <;> linarith
    obtain ⟨y,hy,hb⟩ := rootCostWith_match d l addr b _ _ x _ hm hc hx
    exact ⟨y,(rootCost_quartet d l addr a c b e y).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl hy)))),hb⟩
  · have hm : lca addr (.fork a (.fork b e)) = lca addr (.fork e (.fork a b)) := by
      exact lcp_cycle _ _ _
    have h₁ := three_cost_bounds d l addr hd hl H ha e a b
    have h₂ := three_cost_bounds d l addr hd hl H ha a b e
    have hc : |cost d l addr (.fork a (.fork b e))-cost d l addr (.fork e (.fork a b))| ≤
        3*(d+2*l*H) := by apply abs_le.mpr; constructor <;> linarith
    obtain ⟨y,hy,hb⟩ := rootCostWith_match d l addr c _ _ x _ hm hc hx
    exact ⟨y,(rootCost_quartet d l addr a c b e y).mpr
      (Or.inr (Or.inr (Or.inl hy))),hb⟩
  · have hm : lca addr (.fork b (.fork a c)) = lca addr (.fork c (.fork a b)) := by
      simp only [lca]
      rw [lcp_left_comm (lca addr b) (lca addr a) (lca addr c),lcp_cycle]
    have h₁ := three_cost_bounds d l addr hd hl H ha c a b
    have h₂ := three_cost_bounds d l addr hd hl H ha b a c
    have hc : |cost d l addr (.fork b (.fork a c))-cost d l addr (.fork c (.fork a b))| ≤
        3*(d+2*l*H) := by apply abs_le.mpr; constructor <;> linarith
    obtain ⟨y,hy,hb⟩ := rootCostWith_match d l addr e _ _ x _ hm hc hx
    exact ⟨y,(rootCost_quartet d l addr a c b e y).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr hy)))),hb⟩

theorem quartet_best_bound (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) (a b c e : Tree A) :
    |bestRoot d l addr (.fork (.fork a c) (.fork b e))-
      bestRoot d l addr (.fork (.fork a b) (.fork c e))| ≤ 3*(d+2*l*H) := by
  obtain ⟨y,hy,hyb⟩ := quartet_root_match d l addr hd hl H ha a b c e _
    (bestRoot_attained d l addr _)
  obtain ⟨z,hz,hzb⟩ := quartet_root_match d l addr hd hl H ha a c b e _
    (bestRoot_attained d l addr _)
  have hymin := bestRoot_le d l addr _ hy
  have hzmin := bestRoot_le d l addr _ hz
  have hyabs := abs_le.mp hyb
  have hzabs := abs_le.mp hzb
  apply abs_le.mpr
  constructor <;> linarith

theorem nni_cost_bound (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) {t u : Tree A} (h : NNIStep t u) :
    |bestRoot d l addr u-bestRoot d l addr t| ≤ 3*(d+2*l*H) := by
  obtain ⟨a,b,c,e,ht,hu⟩ := h
  rw [bestRoot_rootEq d l addr ht,bestRoot_rootEq d l addr hu]
  exact quartet_best_bound d l addr hd hl H ha a b c e

theorem walk_cost_bound (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) {n : ℕ} {t u : Tree A} (h : Walk n t u) :
    |bestRoot d l addr u-bestRoot d l addr t| ≤ (n : ℝ)*(3*(d+2*l*H)) := by
  induction h with
  | zero t => simp
  | @succ n t u v h hstep ih =>
    have hs := abs_le.mp (nni_cost_bound d l addr hd hl H ha hstep)
    have hi := abs_le.mp ih
    apply abs_le.mpr
    push_cast
    constructor <;> nlinarith

theorem within_cost_bound (hd : 0 ≤ d) (hl : 0 ≤ l) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) {k : ℕ} {t u : Tree A} (h : Within k t u) :
    |bestRoot d l addr u-bestRoot d l addr t| ≤ (k : ℝ)*(3*(d+2*l*H)) := by
  obtain ⟨n,hn,hw⟩ := h
  have hb := walk_cost_bound d l addr hd hl H ha hw
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast hn
  have hM : 0 ≤ 3*(d+2*l*H) := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right hnk hM)

theorem species_within_bound [DecidableEq A] (S : Species A) {k : ℕ} {t u : Tree A}
    (h : Within k t u) :
    |bestRoot 1 1 (address S.tree) u-bestRoot 1 1 (address S.tree) t| ≤
      (k : ℝ)*nniBound (tips S.tree) := by
  have hb := within_cost_bound 1 1 (address S.tree) (by norm_num) (by norm_num)
    (height S.tree) (address_length S.tree) h
  have ht := height_bound S.tree
  have hp := tips_pos S.tree
  have hn : 1+2*height S.tree ≤ 2*tips S.tree-1 := by omega
  have hn' : (1 : ℝ)+2*height S.tree ≤ (2*tips S.tree-1 : ℕ) := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := by positivity
  have hb' : (3 : ℝ)*(1+2*1*height S.tree) ≤ nniBound (tips S.tree) := by
    simp only [nniBound,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  exact le_trans hb (mul_le_mul_of_nonneg_left hb' hk)

end FixedRadiusHardness
