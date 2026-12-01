import ATRSpan.Comb
import ATRSpan.TensorAssembly

/-! Actual positive ATR-tree witnesses for all tensor generators.  The only
moment hypotheses are local weighted moments; no spanning conclusion is assumed. -/
noncomputable section
open scoped BigOperators
namespace ATRSpan

variable {ι κ J : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Relabel a product tensor by an actual leaf bijection. -/
theorem relabel_modeTensor (π : κ → ℝ) (f : J → κ → ℝ) (t : Shape)
    (labels : Shape.Leaf t ≃ ι) (m : ι → Option J) :
    relabelTensor t labels (modeTensor π f (m ∘ labels)) = modeTensor π f m := by
  funext x
  exact labels.prod_comp (fun i => π (x i) * modeValue f (m i) (x i))

/-- A leaf bijection may prescribe any three distinct leaves. -/
theorem exists_comb_labels_three (n : ℕ) (hcard : Fintype.card ι = n+3)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ labels : Shape.Leaf (comb (n+1)) ≃ ι,
      labels (combFirst (n+1)) = a ∧
      labels (combLastLeft (n+1)) = b ∧
      labels (combLastRight (n+1)) = c := by
  let e : Shape.Leaf (comb (n+1)) ≃ ι :=
    Fintype.equivOfCardEq (by rw [card_comb_leaf, hcard]; omega)
  let v : Fin 3 → Shape.Leaf (comb (n+1)) :=
    ![combFirst (n+1), combLastLeft (n+1), combLastRight (n+1)]
  have hv : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [v, combFirst_ne_left, combFirst_ne_right, combLastLeft_ne_right,
        Ne.symm (combFirst_ne_left n), Ne.symm (combFirst_ne_right (n+1)),
        Ne.symm (combLastLeft_ne_right (n+1))]
  let w : Fin 3 → ι := ![a,b,c]
  have hw : Function.Injective w := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [w, hab, hac, hbc, Ne.symm hab,
      Ne.symm hac, Ne.symm hbc]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ v) w (e.injective.comp hv) hw
  refine ⟨e.trans σ, ?_, ?_, ?_⟩
  · simpa [Equiv.trans_apply, Function.comp_apply, v, w] using hσ 0
  · simpa [Equiv.trans_apply, Function.comp_apply, v, w] using hσ 1
  · simpa [Equiv.trans_apply, Function.comp_apply, v, w] using hσ 2

theorem exists_comb_labels_pair (n : ℕ) (hcard : Fintype.card ι = n+2)
    (a b : ι) (hab : a ≠ b) :
    ∃ labels : Shape.Leaf (comb n) ≃ ι,
      labels (combFirst n) = a ∧ labels (combLastRight n) = b := by
  let e : Shape.Leaf (comb n) ≃ ι :=
    Fintype.equivOfCardEq (by rw [card_comb_leaf, hcard])
  let v : Fin 2 → Shape.Leaf (comb n) := ![combFirst n, combLastRight n]
  have hv : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [v, combFirst_ne_right, Ne.symm (combFirst_ne_right n)]
  let w : Fin 2 → ι := ![a,b]
  have hw : Function.Injective w := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [w, hab, Ne.symm hab]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ v) w (e.injective.comp hv) hw
  refine ⟨e.trans σ, ?_, ?_⟩
  · simpa [Equiv.trans_apply, Function.comp_apply, v, w] using hσ 0
  · simpa [Equiv.trans_apply, Function.comp_apply, v, w] using hσ 1

def selectedMode (S : Finset ι) (mode : S → J) (i : ι) : Option J :=
  if h : i ∈ S then some (mode ⟨i,h⟩) else none

theorem modeTensor_selected (π : κ → ℝ) (f : J → κ → ℝ)
    (S : Finset ι) (mode : S → J) :
    modeTensor π f (selectedMode S mode) = basisInteraction π f S mode := by
  let v : ι → κ → ℝ := fun i b => if h : i ∈ S then π b * f (mode ⟨i,h⟩) b else 0
  have hv : (fun i : S => fun b => π b * f (mode i) b) = (fun i : S => v i) := by
    funext i b
    simp [v, i.property]
  rw [basisInteraction, hv, interactionML_centeredMonomial]
  funext x
  unfold modeTensor SBDSpan.centeredMonomial
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [selectedMode, v, hi, modeValue]

/-- Every interaction supported on at least three taxa is in the actual ATR tree span. -/
theorem highInteraction_mem (π : κ → ℝ) (f : J → κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (hm : MeanZero π f) (ho : Orthogonal π f)
    (hq : ∀ j, squareMoment π f j ≠ 0)
    (hc : ∀ i j k, cubicMoment π f (some i) (some j) (some k) ≠ 0)
    (S : Finset ι) (hS : 3 ≤ S.card) (mode : S → J) :
    basisInteraction π f S mode ∈ phyloSpan π := by
  obtain ⟨a,b,c,ha,hb,hcS,hab,hac,hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < S.card by omega)
  let n := Fintype.card ι - 3
  have hcard : Fintype.card ι = n+3 := by
    have := S.card_le_univ
    dsimp [n]
    omega
  obtain ⟨labels, hfirst, hleft, hright⟩ :=
    exists_comb_labels_three n hcard a b c hab hac hbc
  let m := selectedMode S mode
  have hf : (m ∘ labels) (combFirst (n+1)) = some (mode ⟨a,ha⟩) := by
    simp [m, selectedMode, Function.comp_apply, hfirst, ha]
  have hl : (m ∘ labels) (combLastLeft (n+1)) ≠ none := by
    simp [m, selectedMode, Function.comp_apply, hleft, hb]
  have hr : (m ∘ labels) (combLastRight (n+1)) ≠ none := by
    simp [m, selectedMode, Function.comp_apply, hright, hcS]
  have h := comb_high_modeTensor_mem π f (mode ⟨a,ha⟩) hπ hs hm ho hq hc n
    (m ∘ labels) hf hl hr
  have hrb := relabel_mem_phyloSpan π (comb (n+1)) labels _ h
  rw [relabel_modeTensor, modeTensor_selected] at hrb
  exact hrb

/-- A common centered contrast at two leaves is produced by a comb with one spectral mode. -/
theorem pair_square_mem (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (i j : ι) (hij : i ≠ j) (u : κ → ℝ) (hu : ∑ a, u a = 0) :
    pairInteraction π i j u u ∈ phyloSpan π := by
  by_cases hz : ∀ a, u a = 0
  · have he : pairInteraction π i j u u = 0 := by
      funext x
      rw [pairInteraction_apply π i j hij]
      simp [hz]
    rw [he]
    exact (phyloSpan π).zero_mem
  obtain ⟨a, ha⟩ := not_forall.mp hz
  let f : Unit → κ → ℝ := fun _ b => u b / π b
  have hprod (b : κ) : π b * f () b = u b := by
    dsimp [f]
    field_simp [ne_of_gt (hπ b)]
  have hm : MeanZero π f := by
    intro k
    cases k
    simpa only [hprod] using hu
  have ho : Orthogonal π f := by
    intro k l hkl
    exact False.elim (hkl (Subsingleton.elim k l))
  have hq : 0 < squareMoment π f () := by
    apply Finset.sum_pos'
    · intro b _
      exact mul_nonneg (le_of_lt (hπ b)) (mul_self_nonneg (f () b))
    · refine ⟨a, Finset.mem_univ a, mul_pos (hπ a) ?_⟩
      exact mul_self_pos.mpr (div_ne_zero ha (ne_of_gt (hπ a)))
  let n := Fintype.card ι - 2
  have hcard : Fintype.card ι = n+2 := by
    have htwo := Fintype.one_lt_card_iff.mpr ⟨i,j,hij⟩
    dsimp [n]
    omega
  obtain ⟨labels, hfirst, hlast⟩ := exists_comb_labels_pair n hcard i j hij
  let m : ι → Option Unit := fun k => if k = i ∨ k = j then some () else none
  have hmodes : pairModes () n = m ∘ labels := by
    funext k
    have hki : labels k = i ↔ k = combFirst n := by
      rw [← hfirst]
      exact labels.injective.eq_iff
    have hkj : labels k = j ↔ k = combLastRight n := by
      rw [← hlast]
      exact labels.injective.eq_iff
    simp [pairModes, m, Function.comp_apply, hki, hkj]
  have h := comb_pair_modeTensor_mem π f () hπ hs hm ho (ne_of_gt hq) n
  rw [hmodes] at h
  have hrb := relabel_mem_phyloSpan π (comb n) labels _ h
  rw [relabel_modeTensor] at hrb
  have he : modeTensor π f m = pairInteraction π i j u u := by
    have hv : (fun k : ({i,j} : Finset ι) => if (k : ι) = i then u else u) =
        (fun _ : ({i,j} : Finset ι) => u) := by funext k; split_ifs <;> rfl
    rw [pairInteraction, hv, interactionML_centeredMonomial π {i,j} (fun _ => u)]
    funext x
    unfold modeTensor SBDSpan.centeredMonomial
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k = i ∨ k = j
    · simp [m, hk, modeValue, hprod, Finset.mem_insert, Finset.mem_singleton]
    · simp [m, hk, modeValue, Finset.mem_insert, Finset.mem_singleton]
  rw [he] at hrb
  exact hrb

/-- All-refresh transitions give the independent leaf distribution. -/
theorem treeLaw_refresh (π : κ → ℝ) (hs : ∑ a, π a = 1) (t : Shape) :
    treeLaw π t (fun _ => refresh π) = SBDSpan.base π := by
  induction t with
  | leaf =>
    funext x
    rw [treeLaw_leaf]
    simp [SBDSpan.base, SBDSpan.productLaw, Shape.Leaf]
  | fork l r hl hr =>
    funext x
    rw [treeLaw_fork]
    change (∑ a, π a * treeLaw π l (fun _ => refresh π) (leftPattern x) *
      treeLaw π r (fun _ => refresh π) (rightPattern x)) = _
    rw [hl, hr]
    simp only [← Finset.sum_mul, hs, one_mul]
    simp [SBDSpan.base, SBDSpan.productLaw, Shape.Leaf, Fintype.prod_sum_type,
      leftPattern, rightPattern]

theorem refresh_good (π : κ → ℝ) (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1)
    (t : Shape) : GoodTreeKernels π t (fun _ => refresh π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e a b
    exact hπ b
  · intro e a
    exact hs
  · intro e b
    simp [Stationary, refresh, ← Finset.sum_mul, hs]
  · intro e a b
    exact mul_comm _ _
  · intro e d
    rfl

theorem exists_shape_labels [Nonempty ι] : ∃ t : Shape, Nonempty (Shape.Leaf t ≃ ι) := by
  by_cases hone : Fintype.card ι = 1
  · exact ⟨.leaf, ⟨Fintype.equivOfCardEq (by simp [Shape.Leaf, hone])⟩⟩
  · refine ⟨comb (Fintype.card ι - 2), ⟨Fintype.equivOfCardEq ?_⟩⟩
    rw [card_comb_leaf]
    have := Fintype.card_pos (α := ι)
    omega

theorem base_mem_phyloSpan [Nonempty ι] (π : κ → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) :
    SBDSpan.base (ι := ι) π ∈ phyloSpan π := by
  obtain ⟨t, ⟨labels⟩⟩ := exists_shape_labels (ι := ι)
  have ht : SBDSpan.base (ι := Shape.Leaf t) π ∈ treeSpan π t := by
    rw [← treeLaw_refresh π hs t]
    exact Submodule.subset_span ⟨_, refresh_good π hπ hs t, rfl⟩
  have h := relabel_mem_phyloSpan π t labels _ ht
  have he : relabelTensor t labels (SBDSpan.base π) = SBDSpan.base (ι := ι) π := by
    funext x
    exact labels.prod_comp (fun i => π (x i))
  rw [he] at h
  exact h

end ATRSpan
