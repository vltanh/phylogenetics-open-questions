import ShrinkingEdge.ModelDefs

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

theorem kernel_symm (r : ℕ) (a : ℝ) (i j : Fin r) :
    kernel r a i j = kernel r a j i := by
  simp [kernel, eq_comm]

theorem kernel_total (r : ℕ) (hr : 0 < r) (a : ℝ) (i : Fin r) :
    (∑ j, kernel r a i j) = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  calc
    (∑ j, kernel r a i j) = a + (r : ℝ) * ((1 - a) / r) := by
      simp [kernel, Finset.sum_add_distrib]
    _ = 1 := by field_simp; ring

theorem kernel_nonneg (r : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (i j : Fin r) : 0 ≤ kernel r a i j := by
  have hd : 0 ≤ (1 - a) / (r : ℝ) :=
    div_nonneg (sub_nonneg.mpr ha.2) (Nat.cast_nonneg r)
  unfold kernel
  split_ifs <;> linarith [ha.1]

theorem kernel_pos (r : ℕ) (hr : 0 < r) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a < 1) (i j : Fin r) : 0 < kernel r a i j := by
  have hd : 0 < (1 - a) / (r : ℝ) :=
    div_pos (sub_pos.mpr ha') (by exact_mod_cast hr)
  unfold kernel
  split_ifs <;> linarith

theorem kernel_diag_pos (r : ℕ) (hr : 0 < r) (a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (i : Fin r) : 0 < kernel r a i i := by
  by_cases h : a = 1
  · simp [h, kernel]
  · have ha' : a < 1 := by
      rcases lt_or_eq_of_le ha.2 with hlt | heq
      · exact hlt
      · exact False.elim (h heq)
    exact kernel_pos r hr a ha.1 ha' i i

/-- Composition follows directly from the finite transition matrices. -/
theorem kernel_comp (r : ℕ) (hr : 0 < r) (a b : ℝ) (i k : Fin r) :
    (∑ j, kernel r a i j * kernel r b j k) = kernel r (a * b) i k := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  have expand (j : Fin r) :
      kernel r a i j * kernel r b j k =
      (if i = j then if j = k then a * b else 0 else 0) +
      (if i = j then a * ((1 - b) / r) else 0) +
      (if j = k then ((1 - a) / r) * b else 0) +
      ((1 - a) / r) * ((1 - b) / r) := by
    unfold kernel
    split_ifs <;> ring
  simp_rw [expand, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold kernel
  split_ifs <;> field_simp <;> ring

theorem kernel_dot (r : ℕ) (hr : 0 < r) (a b : ℝ) (i j : Fin r) :
    (∑ k, kernel r a i k * kernel r b j k) = kernel r (a * b) i j := by
  calc
    _ = ∑ k, kernel r a i k * kernel r b k j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [kernel_symm r b j k]
    _ = _ := kernel_comp r hr a b i j

theorem tensor_total {α : Type*} [Fintype α] (f₀ f₁ f₂ f₃ : α → ℝ) :
    (∑ x : α × α × α × α, tensor4 f₀ f₁ f₂ f₃ x) =
      (∑ a, f₀ a) * (∑ a, f₁ a) * (∑ a, f₂ a) * (∑ a, f₃ a) := by
  simp [tensor4, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    mul_assoc]

/-- Marginalizing the other two leaves is finite tensor contraction. -/
theorem tensor_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (f₀ f₁ f₂ f₃ : α → ℝ)
    (h₀ : (∑ a, f₀ a) = 1) (h₁ : (∑ a, f₁ a) = 1)
    (h₂ : (∑ a, f₂ a) = 1) (h₃ : (∑ a, f₃ a) = 1) :
    (∑ x, if x.1 = x.2.1 then tensor4 f₀ f₁ f₂ f₃ x else 0) = (∑ a, f₀ a * f₁ a) ∧
    (∑ x, if x.1 = x.2.2.1 then tensor4 f₀ f₁ f₂ f₃ x else 0) = (∑ a, f₀ a * f₂ a) ∧
    (∑ x, if x.1 = x.2.2.2 then tensor4 f₀ f₁ f₂ f₃ x else 0) = (∑ a, f₀ a * f₃ a) ∧
    (∑ x, if x.2.1 = x.2.2.1 then tensor4 f₀ f₁ f₂ f₃ x else 0) = (∑ a, f₁ a * f₂ a) ∧
    (∑ x, if x.2.1 = x.2.2.2 then tensor4 f₀ f₁ f₂ f₃ x else 0) = (∑ a, f₁ a * f₃ a) ∧
    (∑ x, if x.2.2.1 = x.2.2.2 then tensor4 f₀ f₁ f₂ f₃ x else 0) = (∑ a, f₂ a * f₃ a) := by
  repeat' constructor
  all_goals
    simp [tensor4, Fintype.sum_prod_type, Finset.sum_ite_irrel,
      ← Finset.mul_sum, ← Finset.sum_mul, h₀, h₁, h₂, h₃,
      mul_comm, mul_left_comm, mul_assoc]

theorem mixture_event {α β : Type*} [Fintype α] [Fintype β]
    (w : β → ℝ) (f : β → α → ℝ) (E : α → Prop) [DecidablePred E] :
    (∑ x, if E x then ∑ h, w h * f h x else 0) =
      ∑ h, w h * (∑ x, if E x then f h x else 0) := by
  calc
    _ = ∑ x, ∑ h, w h * (if E x then f h x else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : E x <;> simp [hx]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

theorem hidden_total (r : ℕ) (hr : 0 < r) (y : ℝ) :
    (∑ h, hiddenLaw r y h) = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  simp [hiddenLaw, Fintype.sum_prod_type, ← Finset.mul_sum, kernel_total r hr,
    hr']

theorem hidden_dot (r : ℕ) (hr : 0 < r) (y z : ℝ) :
    (∑ h, hiddenLaw r y h * kernel r z h.1 h.2) =
      y * z + (1 - y * z) / r := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  calc
    _ = (r : ℝ)⁻¹ * ∑ i, ∑ j, kernel r y i j * kernel r z i j := by
      simp [hiddenLaw, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    _ = (r : ℝ)⁻¹ * ∑ i, kernel r (y * z) i i := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact kernel_dot r hr y z i i
    _ = _ := by simp [kernel]; field_simp

theorem quartetLaw_total (r : ℕ) (hr : 0 < r) (a b y c d : ℝ) :
    (∑ x, quartetLaw r a b y c d x) = 1 := by
  unfold quartetLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, tensor_total]
  simp [kernel_total r hr, hidden_total r hr]

theorem quartetLaw_nonneg (r : ℕ) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (x : Pattern r) : 0 ≤ quartetLaw r a b y c d x := by
  rcases h with ⟨ha,hb,hy,hc,hd⟩
  apply Finset.sum_nonneg
  intro z _
  dsimp [hiddenLaw, tensor4]
  have h₀ := kernel_nonneg r a ha z.1 x.1
  have h₁ := kernel_nonneg r b hb z.1 x.2.1
  have h₂ := kernel_nonneg r c hc z.2 x.2.2.1
  have h₃ := kernel_nonneg r d hd z.2 x.2.2.2
  have hi := kernel_nonneg r y hy z.1 z.2
  positivity

theorem quartetLaw_isLaw (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) : IsLaw (quartetLaw r a b y c d) :=
  ⟨quartetLaw_nonneg r a b y c d h, quartetLaw_total r hr a b y c d⟩

theorem quartetLaw_pos (r : ℕ) (hr : 0 < r) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) (ha : a < 1) (hb : b < 1)
    (hc : c < 1) (hd : d < 1) (x : Pattern r) : 0 < quartetLaw r a b y c d x := by
  let z : Fin r := ⟨0,hr⟩
  have hterm : 0 < hiddenLaw r y (z,z) *
      tensor4 (kernel r a z) (kernel r b z) (kernel r c z) (kernel r d z) x := by
    have h₀ := kernel_pos r hr a h.1.1 ha z x.1
    have h₁ := kernel_pos r hr b h.2.1.1 hb z x.2.1
    have h₂ := kernel_pos r hr c h.2.2.2.1.1 hc z x.2.2.1
    have h₃ := kernel_pos r hr d h.2.2.2.2.1 hd z x.2.2.2
    have hi := kernel_diag_pos r hr y h.2.2.1 z
    have hp : 0 < (r : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hr)
    dsimp [hiddenLaw, tensor4]
    positivity
  apply lt_of_lt_of_le hterm
  unfold quartetLaw
  exact Finset.single_le_sum (f := fun u : Fin r × Fin r =>
      hiddenLaw r y u * tensor4 (kernel r a u.1) (kernel r b u.1) (kernel r c u.2)
        (kernel r d u.2) x) (fun u _ => by
    have h₀ := kernel_nonneg r a h.1 u.1 x.1
    have h₁ := kernel_nonneg r b h.2.1 u.1 x.2.1
    have h₂ := kernel_nonneg r c h.2.2.2.1 u.2 x.2.2.1
    have h₃ := kernel_nonneg r d h.2.2.2.2 u.2 x.2.2.2
    have hi := kernel_nonneg r y h.2.2.1 u.1 u.2
    dsimp [hiddenLaw, tensor4]
    positivity) (Finset.mem_univ (z,z))

theorem quartet_match_probabilities (r : ℕ) (hr : 0 < r) (a b y c d : ℝ) :
    (∑ x, if leaf x 0 = leaf x 1 then quartetLaw r a b y c d x else 0) =
      a*b + (1-a*b)/r ∧
    (∑ x, if leaf x 0 = leaf x 2 then quartetLaw r a b y c d x else 0) =
      y*(a*c) + (1-y*(a*c))/r ∧
    (∑ x, if leaf x 0 = leaf x 3 then quartetLaw r a b y c d x else 0) =
      y*(a*d) + (1-y*(a*d))/r ∧
    (∑ x, if leaf x 1 = leaf x 2 then quartetLaw r a b y c d x else 0) =
      y*(b*c) + (1-y*(b*c))/r ∧
    (∑ x, if leaf x 1 = leaf x 3 then quartetLaw r a b y c d x else 0) =
      y*(b*d) + (1-y*(b*d))/r ∧
    (∑ x, if leaf x 2 = leaf x 3 then quartetLaw r a b y c d x else 0) =
      c*d + (1-c*d)/r := by
  have ht (h : Fin r × Fin r) := tensor_pairs
    (kernel r a h.1) (kernel r b h.1) (kernel r c h.2) (kernel r d h.2)
    (kernel_total r hr a h.1) (kernel_total r hr b h.1)
    (kernel_total r hr c h.2) (kernel_total r hr d h.2)
  have calcPair (E : Pattern r → Prop) [DecidablePred E] :=
    mixture_event (hiddenLaw r y)
      (fun h => tensor4 (kernel r a h.1) (kernel r b h.1)
        (kernel r c h.2) (kernel r d h.2)) E
  repeat' constructor
  · change (∑ x : Pattern r, if x.1 = x.2.1 then quartetLaw r a b y c d x else 0) = _
    unfold quartetLaw
    rw [calcPair (fun x => x.1 = x.2.1)]
    simp_rw [fun h => (ht h).1, kernel_dot r hr]
    simp [kernel, ← Finset.sum_mul, hidden_total r hr]
  · change (∑ x : Pattern r, if x.1 = x.2.2.1 then quartetLaw r a b y c d x else 0) = _
    unfold quartetLaw
    rw [calcPair (fun x => x.1 = x.2.2.1)]
    simp_rw [fun h => (ht h).2.1, kernel_dot r hr]
    exact hidden_dot r hr y (a*c)
  · change (∑ x : Pattern r, if x.1 = x.2.2.2 then quartetLaw r a b y c d x else 0) = _
    unfold quartetLaw
    rw [calcPair (fun x => x.1 = x.2.2.2)]
    simp_rw [fun h => (ht h).2.2.1, kernel_dot r hr]
    exact hidden_dot r hr y (a*d)
  · change (∑ x : Pattern r, if x.2.1 = x.2.2.1 then quartetLaw r a b y c d x else 0) = _
    unfold quartetLaw
    rw [calcPair (fun x => x.2.1 = x.2.2.1)]
    simp_rw [fun h => (ht h).2.2.2.1, kernel_dot r hr]
    exact hidden_dot r hr y (b*c)
  · change (∑ x : Pattern r, if x.2.1 = x.2.2.2 then quartetLaw r a b y c d x else 0) = _
    unfold quartetLaw
    rw [calcPair (fun x => x.2.1 = x.2.2.2)]
    simp_rw [fun h => (ht h).2.2.2.2.1, kernel_dot r hr]
    exact hidden_dot r hr y (b*d)
  · change (∑ x : Pattern r, if x.2.2.1 = x.2.2.2 then quartetLaw r a b y c d x else 0) = _
    unfold quartetLaw
    rw [calcPair (fun x => x.2.2.1 = x.2.2.2)]
    simp_rw [fun h => (ht h).2.2.2.2.2, kernel_dot r hr]
    simp [kernel, ← Finset.sum_mul, hidden_total r hr]

theorem corr_of_match (r : ℕ) (hr : 2 ≤ r) (p : Pattern r → ℝ)
    (i j : Fin 4) (z : ℝ)
    (hz : (∑ x, if leaf x i = leaf x j then p x else 0) = z + (1-z)/r) :
    corr r p i j = z := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have hh : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  unfold corr
  rw [hz]
  field_simp
  ring

theorem quartet_correlations (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    corr r (quartetLaw r a b y c d) 0 1 = a*b ∧
    corr r (quartetLaw r a b y c d) 0 2 = y*(a*c) ∧
    corr r (quartetLaw r a b y c d) 0 3 = y*(a*d) ∧
    corr r (quartetLaw r a b y c d) 1 2 = y*(b*c) ∧
    corr r (quartetLaw r a b y c d) 1 3 = y*(b*d) ∧
    corr r (quartetLaw r a b y c d) 2 3 = c*d := by
  have h := quartet_match_probabilities r (by omega) a b y c d
  exact ⟨corr_of_match r hr _ _ _ _ h.1,
    corr_of_match r hr _ _ _ _ h.2.1,
    corr_of_match r hr _ _ _ _ h.2.2.1,
    corr_of_match r hr _ _ _ _ h.2.2.2.1,
    corr_of_match r hr _ _ _ _ h.2.2.2.2.1,
    corr_of_match r hr _ _ _ _ h.2.2.2.2.2⟩

theorem gap2_true (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap2 r (quartetLaw r a b y c d) = a*b*c*d*(1-y^2) := by
  have h := quartet_correlations r hr a b y c d
  rw [gap2, h.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1]
  ring

theorem gap3_true (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap3 r (quartetLaw r a b y c d) = a*b*c*d*(1-y^2) := by
  have h := quartet_correlations r hr a b y c d
  rw [gap3, h.1, h.2.2.2.2.2, h.2.1, h.2.2.2.2.1]
  ring

theorem law_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (p : β → ℝ) (hp : IsLaw p) (e : α ≃ β) : IsLaw (fun x => p (e x)) := by
  refine ⟨fun x => hp.1 (e x), ?_⟩
  rw [e.sum_comp]
  exact hp.2

theorem topologyLaw_isLaw (r : ℕ) (hr : 0 < r) (τ : Fin 3) (a b y c d : ℝ)
    (h : ValidEdges a b y c d) : IsLaw (topologyLaw r τ a b y c d) := by
  unfold topologyLaw
  split_ifs
  · exact quartetLaw_isLaw r hr a b y c d h
  · apply law_comp_equiv _ _ (swap12 r)
    exact quartetLaw_isLaw r hr a c y b d
      ⟨h.1,h.2.2.2.1,h.2.2.1,h.2.1,h.2.2.2.2⟩
  · apply law_comp_equiv _ _ (swap13 r)
    exact quartetLaw_isLaw r hr a d y c b
      ⟨h.1,h.2.2.2.2,h.2.2.1,h.2.2.2.1,h.2.1⟩

theorem corr_symm (r : ℕ) (p : Pattern r → ℝ) (i j : Fin 4) :
    corr r p i j = corr r p j i := by simp [corr, eq_comm]

theorem corr_relabel (r : ℕ) (p : Pattern r → ℝ) (e : Pattern r ≃ Pattern r)
    (i j k l : Fin 4)
    (hi : ∀ x, leaf (e x) k = leaf x i) (hj : ∀ x, leaf (e x) l = leaf x j) :
    corr r (fun x => p (e x)) i j = corr r p k l := by
  have he : (∑ x, if leaf x i = leaf x j then p (e x) else 0) =
      ∑ x, if leaf x k = leaf x l then p x else 0 := by
    calc
      _ = ∑ x, if leaf (e x) k = leaf (e x) l then p (e x) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hi, hj]
      _ = _ := e.sum_comp (fun x => if leaf x k = leaf x l then p x else 0)
  simp only [corr, he]

theorem gap2_wrong (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap2 r (topologyLaw r 1 a b y c d) = 0 := by
  let p := quartetLaw r a c y b d
  change gap2 r (fun x => p (swap12 r x)) = 0
  have h := quartet_correlations r hr a c y b d
  unfold gap2
  rw [corr_relabel r p (swap12 r) 0 1 0 2 (by intro x; rfl) (by intro x; rfl),
    corr_relabel r p (swap12 r) 2 3 1 3 (by intro x; rfl) (by intro x; rfl),
    corr_relabel r p (swap12 r) 0 3 0 3 (by intro x; rfl) (by intro x; rfl),
    corr_relabel r p (swap12 r) 1 2 2 1 (by intro x; rfl) (by intro x; rfl),
    corr_symm r p 2 1]
  change corr r (quartetLaw r a c y b d) 0 2 * corr r (quartetLaw r a c y b d) 1 3 -
    corr r (quartetLaw r a c y b d) 0 3 * corr r (quartetLaw r a c y b d) 1 2 = 0
  rw [h.2.1, h.2.2.2.2.1, h.2.2.1, h.2.2.2.1]
  ring

theorem gap3_wrong (r : ℕ) (hr : 2 ≤ r) (a b y c d : ℝ) :
    gap3 r (topologyLaw r 2 a b y c d) = 0 := by
  let p := quartetLaw r a d y c b
  change gap3 r (fun x => p (swap13 r x)) = 0
  have h := quartet_correlations r hr a d y c b
  unfold gap3
  rw [corr_relabel r p (swap13 r) 0 1 0 3 (by intro x; rfl) (by intro x; rfl),
    corr_relabel r p (swap13 r) 2 3 2 1 (by intro x; rfl) (by intro x; rfl),
    corr_relabel r p (swap13 r) 0 2 0 2 (by intro x; rfl) (by intro x; rfl),
    corr_relabel r p (swap13 r) 1 3 3 1 (by intro x; rfl) (by intro x; rfl),
    corr_symm r p 2 1, corr_symm r p 3 1]
  change corr r (quartetLaw r a d y c b) 0 3 * corr r (quartetLaw r a d y c b) 1 2 -
    corr r (quartetLaw r a d y c b) 0 2 * corr r (quartetLaw r a d y c b) 1 3 = 0
  rw [h.2.2.1, h.2.2.2.1, h.2.1, h.2.2.2.2.1]
  ring

end
end ShrinkingEdge
