import MinSGTGap.Feasibility

namespace MinSGTGap
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Exact gene count of the reduction, with every species represented by
one gene. The two stretched root branches each contribute n+1 dummy genes. -/
theorem feasible_gene_count (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (u : Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u) :
    (leaves u).card = 2 * Fintype.card V + 2 * (n+1) := by
  have hdis : Disjoint
      ((Finset.univ : Finset (V × Bool)).image (Sum.inl : V × Bool → Sum (V × Bool) Path))
      ((leaves (dummyTree n)).image (Sum.inr : Path → Sum (V × Bool) Path)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a,_,ha⟩
    rcases Finset.mem_image.mp hy with ⟨p,_,hp⟩
    have hbad := ha.trans hp.symm
    cases hbad
  rw [hu.2.1,Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ,Fintype.card_prod,Fintype.card_bool,dummyTree_size]
  omega

theorem address_nonempty (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b) (a : V × Bool) : address a ≠ [] := by
  intro heq
  have h := hhead a.1 a.2
  rw [heq] at h
  cases h

theorem full_base_bound (address : V × Bool → Path) (h : ℕ)
    (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (t : Tree (V × Bool)) (ht : Valid t) (hfull : ∀ v b, (v,b) ∈ leaves t) :
    dlCost address t ≤ (baseBound (Fintype.card V) h : ℤ) := by
  have hleaves := full_leaves_eq_univ t hfull
  have hc := leaf_count t ht
  rw [hleaves,Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at hc
  have hc' : internalCount t = 2 * Fintype.card V - 1 := by omega
  have hcost := dlCost_upper address t (fun a _ => hdepth a.1 a.2)
  rw [hc'] at hcost
  simpa only [baseBound,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using hcost

/-- Any feasible full candidate yields a proper coloring. The extractor
uses the smaller of its two actual species-root frontiers. -/
theorem candidate_extraction (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (u : Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u) :
    ∃ k : ℕ, Colorable H k ∧
      2 * ((n+1 : ℕ) : ℤ) * k + 3 ≤ dlCost (fullAddress (n+1) address) u := by
  letI : Nonempty V := ⟨v₀⟩
  rcases feasible_normalization H n v₀ address u hu with ⟨t,ht,hfull,hg,hcost⟩
  have hn : ∀ a ∈ leaves t, address a ≠ [] := fun a _ => address_nonempty address hhead a
  have hr := full_lca_root address hhead t hfull
  have heq := completedTree_side_cost n address t hn hr
  have hbase := dlCost_nonneg address t
  have h0 := side_frontier_colorable H t address hhead ht hg hfull false
  have h1 := side_frontier_colorable H t address hhead ht hg hfull true
  let p₀ := (sideFrontier address false t).length
  let p₁ := (sideFrontier address true t).length
  by_cases hp : p₀ ≤ p₁
  · refine ⟨p₀,h0,?_⟩
    have hpi : (p₀ : ℤ) ≤ p₁ := by exact_mod_cast hp
    rw [hcost,heq]
    change 2 * ((n+1 : ℕ) : ℤ) * p₀ + 3 ≤
      3 + dlCost address t + ((n+1 : ℕ) : ℤ) * ((p₀ : ℤ) + p₁)
    nlinarith
  · refine ⟨p₁,h1,?_⟩
    have hpi : (p₁ : ℤ) ≤ p₀ := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hp))
    rw [hcost,heq]
    change 2 * ((n+1 : ℕ) : ℤ) * p₁ + 3 ≤
      3 + dlCost address t + ((n+1 : ℕ) : ℤ) * ((p₀ : ℤ) + p₁)
    nlinarith

theorem chromatic_lower_bound (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (χ : ℕ) (hχ : ∀ k, Colorable H k → χ ≤ k)
    (u : Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u) :
    2 * ((n+1 : ℕ) : ℤ) * χ + 3 ≤ dlCost (fullAddress (n+1) address) u := by
  rcases candidate_extraction H n v₀ address hhead u hu with ⟨k,hk,hbound⟩
  have hi : (χ : ℤ) ≤ k := by exact_mod_cast hχ k hk
  nlinarith

/-- A proper k-coloring constructs an actual fully sampled feasible
supertree, with its reconciliation cost bounded directly from the tree. -/
theorem coloring_upper_witness (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (h : ℕ) (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (k : ℕ) (hk : Colorable H k) :
    ∃ u : Tree (Sum (V × Bool) Path), FullFeasible H n v₀ u ∧
      dlCost (fullAddress (n+1) address) u ≤
        2 * ((n+1 : ℕ) : ℤ) * k + (baseBound (Fintype.card V) h : ℤ) + 3 := by
  letI : Nonempty V := ⟨v₀⟩
  rcases hk with ⟨color,hcolor⟩
  rcases exists_color_witness H address hhead k color hcolor with ⟨t,ht,hfull,hg,hr,hfront⟩
  have hn : ∀ a ∈ leaves t, address a ≠ [] := fun a _ => address_nonempty address hhead a
  have hcost := completedTree_cost n address t hn hr
  have hbase := full_base_bound address h hdepth t ht hfull
  have hfi : ((frontier address t).length : ℤ) ≤ 2 * k := by exact_mod_cast hfront
  refine ⟨completedTree n t,completedTree_feasible H n v₀ t ht hfull hg,?_⟩
  rw [hcost]
  nlinarith

/-- This statement avoids assuming that an optimum exists: the candidate
is compared with every feasible witness. In particular it applies to an
alpha-approximate optimum. The conclusion is relative to any k-coloring. -/
theorem approximation_transfer (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (hhead : ∀ v b, (address (v,b)).head? = some b)
    (h : ℕ) (hdepth : ∀ v b, (address (v,b)).length ≤ h)
    (hamp : baseBound (Fintype.card V) h + 3 ≤ n+1)
    (χ : ℕ) (hχ : Colorable H χ) (α : ℝ) (hα : 0 ≤ α)
    (u : Tree (Sum (V × Bool) Path)) (hu : FullFeasible H n v₀ u)
    (happrox : ∀ w : Tree (Sum (V × Bool) Path), FullFeasible H n v₀ w →
      (dlCost (fullAddress (n+1) address) u : ℝ) ≤
        α * (dlCost (fullAddress (n+1) address) w : ℝ)) :
    ∃ k : ℕ, Colorable H k ∧ (k : ℝ) ≤ (3/2 : ℝ) * α * χ := by
  rcases candidate_extraction H n v₀ address hhead u hu with ⟨k,hk,hlower⟩
  rcases coloring_upper_witness H n v₀ address hhead h hdepth χ hχ with ⟨w,hw,hupper⟩
  have hsmall : 1 ≤ χ := by
    rcases hχ with ⟨color,_⟩
    have hh := (color v₀).isLt
    omega
  have hsmallR : (1 : ℝ) ≤ χ := by exact_mod_cast hsmall
  have hKR : (0 : ℝ) < (n+1 : ℕ) := by positivity
  have hampR : (baseBound (Fintype.card V) h : ℝ) + 3 ≤ (n+1 : ℕ) := by exact_mod_cast hamp
  have hlowR : 2 * ((n+1 : ℕ) : ℝ) * k + 3 ≤
      (dlCost (fullAddress (n+1) address) u : ℝ) := by exact_mod_cast hlower
  have huppR : (dlCost (fullAddress (n+1) address) w : ℝ) ≤
      2 * ((n+1 : ℕ) : ℝ) * χ + (baseBound (Fintype.card V) h : ℝ) + 3 := by exact_mod_cast hupper
  have hscaled := mul_le_mul_of_nonneg_left huppR hα
  have hscaledAmp := mul_le_mul_of_nonneg_left hampR hα
  have hc := happrox w hw
  have hproduct : (2 * ((n+1 : ℕ) : ℝ)) * k ≤
      (2 * ((n+1 : ℕ) : ℝ)) * (α * ((χ : ℝ) + 1/2)) := by
    nlinarith
  have hkhalf : (k : ℝ) ≤ α * ((χ : ℝ) + 1/2) :=
    (mul_le_mul_left (by positivity : (0 : ℝ) < 2 * ((n+1 : ℕ) : ℝ))).mp hproduct
  refine ⟨k,hk,?_⟩
  nlinarith

end MinSGTGap
