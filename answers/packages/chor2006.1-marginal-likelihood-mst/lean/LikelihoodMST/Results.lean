module

public import LikelihoodMST.Model

@[expose] public section

namespace LikelihoodMST

open scoped BigOperators

noncomputable section

private def norm₂ {X : Type*} [Fintype X] (w : X → ℝ) (f : X → ℝ) : ℝ :=
  Real.sqrt (∑ x, w x * (f x)^2)

private theorem norm₂_const {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∑ x, w x = 1) (c : ℝ) (hc : 0 ≤ c) :
    norm₂ w (fun _ => c) = c := by
  rw [norm₂, ← Finset.sum_mul, hw, one_mul, Real.sqrt_sq hc]

private theorem weighted_cauchy {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (f g : X → ℝ) :
    (∑ x, w x * (f x * g x)) ≤ norm₂ w f * norm₂ w g := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => w x * (f x * g x))
    (f := fun x => w x * (f x)^2) (g := fun x => w x * (g x)^2)
    (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => mul_nonneg (hw x) (sq_nonneg _))
    (fun x _ => le_of_eq (by ring))
  have hp : 0 ≤ norm₂ w f * norm₂ w g :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine le_of_sq_le_sq ?_ hp
  rw [mul_pow, norm₂, norm₂, Real.sq_sqrt, Real.sq_sqrt]
  · exact h
  all_goals exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

private theorem integrate_small_load {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hws : ∑ x, w x = 1)
    (f : J → X → ℝ) (hf : ∀ j x, 0 ≤ f j x)
    (s : Finset J) (hs : s.card ≤ 2) (hconst : ∀ j ∉ s, ∀ x y, f j x = f j y) :
    (∑ x, w x * ∏ j, f j x) ≤ ∏ j, norm₂ w (f j) := by
  classical
  have hX : Nonempty X := by
    by_contra! h
    simp at hws
  let x₀ := Classical.choice hX
  have hfixed (x : X) : (∏ j ∈ sᶜ, f j x) = ∏ j ∈ sᶜ, f j x₀ := by
    exact Finset.prod_congr rfl fun j hj => hconst j (Finset.mem_compl.mp hj) x x₀
  have hnorm : (∏ j ∈ sᶜ, norm₂ w (f j)) = ∏ j ∈ sᶜ, f j x₀ := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [show f j = fun _ => f j x₀ from funext fun x =>
      hconst j (Finset.mem_compl.mp hj) x x₀]
    exact norm₂_const w hws (f j x₀) (hf j x₀)
  simp_rw [← Finset.prod_mul_prod_compl s, hfixed, hnorm, ← mul_assoc, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => hf j x₀)
  have hsmall : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hsmall with hzero | hone | htwo
  · rw [Finset.card_eq_zero.mp hzero]
    simp [hws]
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hone
    simpa [norm₂_const w hws 1 zero_le_one] using weighted_cauchy w hw (f j) (fun _ => 1)
  · obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp htwo
    simpa [hjk] using weighted_cauchy w hw (f j) (f k)

private def expectation {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) : ℝ :=
  ∑ x, (∏ i, w i (x i)) * f x

private theorem expectation_split {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (i : ι) :
    expectation w f =
      expectation (fun j : {j // j ≠ i} => w j)
        (fun y => ∑ a, w i a * f ((Equiv.piSplitAt i Ω).symm (a, y))) := by
  classical
  let e := Equiv.piSplitAt i Ω
  unfold expectation
  rw [← e.symm.sum_comp (fun x => (∏ j, w j (x j)) * f x), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he := e.apply_symm_apply (a, y)
  have hei : e.symm (a, y) i = a := congrArg Prod.fst he
  have hej (j : {j // j ≠ i}) : e.symm (a, y) j = y j := congrFun (congrArg Prod.snd he) j
  have hprod : (∏ j, w j (e.symm (a, y) j)) =
      (∏ j : {j // j ≠ i}, w j (y j)) * w i a := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hei, Finset.prod_subtype (p := fun j => j ≠ i) (F := inferInstance)
      (Finset.univ.erase i) (fun j => by simp) (fun j => w j (e.symm (a, y) j))]
    simp only [hej]
  rw [hprod, mul_assoc]

private theorem read_two_functions {ι J : Type*} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hw : ∀ i, (∀ x, 0 ≤ w i x) ∧ ∑ x, w i x = 1)
    (f : J → (∀ i, Ω i) → ℝ) (hf : ∀ j x, 0 ≤ f j x) (S : J → Finset ι)
    (hdep : ∀ j x y, (∀ i ∈ S j, x i = y i) → f j x = f j y)
    (hload : ∀ i, (Finset.univ.filter (fun j => i ∈ S j)).card ≤ 2) :
    expectation w (fun x => ∏ j, f j x) ≤
      ∏ j, Real.sqrt (expectation w (fun x => (f j x)^2)) := by
  classical
  induction hcard : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    cases isEmpty_or_nonempty ι with
    | inl h =>
      let x₀ : ∀ i, Ω i := fun i => isEmptyElim i
      have hsingle (g : (∀ i, Ω i) → ℝ) : expectation w g = g x₀ := by
        simp only [expectation, Fintype.prod_empty, one_mul]
        exact Fintype.sum_unique g
      simp_rw [hsingle, Real.sqrt_sq (hf _ _)]
      exact le_rfl
    | inr h =>
      let i := Classical.choice h
      let e := Equiv.piSplitAt i Ω
      let w' (j : {j // j ≠ i}) := w j
      let f' (j : J) (y : ∀ l : {l // l ≠ i}, Ω l) :=
        norm₂ (w i) (fun a => f j (e.symm (a, y)))
      let S' (j : J) : Finset {l // l ≠ i} := Finset.univ.filter (fun l => l.val ∈ S j)
      have hlt : Fintype.card {j // j ≠ i} < n := by
        rw [← hcard]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      have hsq (j : J) : expectation w' (fun y => (f' j y)^2) =
          expectation w (fun x => (f j x)^2) := by
        rw [expectation_split w _ i]
        unfold expectation
        apply Finset.sum_congr rfl
        intro y _
        change (∏ l, w' l (y l)) * (f' j y)^2 =
          (∏ l, w' l (y l)) * (∑ a, w i a * (f j (e.symm (a, y)))^2)
        rw [show (f' j y)^2 = ∑ a, w i a * (f j (e.symm (a, y)))^2 from
          Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg ((hw i).1 a) (sq_nonneg _))]
      rw [expectation_split w _ i]
      calc
        _ ≤ expectation w' (fun y => ∏ j, f' j y) := by
          unfold expectation
          apply Finset.sum_le_sum
          intro y _
          have hn : 0 ≤ ∏ j, w' j (y j) := Finset.prod_nonneg fun j _ => (hw j.val).1 _
          apply mul_le_mul_of_nonneg_left _ hn
          apply integrate_small_load (w i) (hw i).1 (hw i).2 _ (fun j x => hf j _) _
            (hload i)
          intro j hj a b
          apply hdep j
          intro l hl
          have hli : l ≠ i := by
            intro h
            subst l
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
          have he₁ := congrFun (congrArg Prod.snd (e.apply_symm_apply (a, y))) ⟨l, hli⟩
          have he₂ := congrFun (congrArg Prod.snd (e.apply_symm_apply (b, y))) ⟨l, hli⟩
          exact he₁.trans he₂.symm
        _ ≤ ∏ j, Real.sqrt (expectation w' (fun y => (f' j y)^2)) := by
          apply ih _ hlt w' (fun j => hw j) f' (fun _ _ => Real.sqrt_nonneg _) S'
          · intro j x y hxy
            unfold f' norm₂
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            congr 2
            apply hdep j
            intro l hl
            by_cases hi : l = i
            · subst l
              exact (congrArg Prod.fst (e.apply_symm_apply (a, x))).trans
                (congrArg Prod.fst (e.apply_symm_apply (a, y))).symm
            · have he₁ := congrFun (congrArg Prod.snd (e.apply_symm_apply (a, x))) ⟨l, hi⟩
              have he₂ := congrFun (congrArg Prod.snd (e.apply_symm_apply (a, y))) ⟨l, hi⟩
              exact he₁.trans ((hxy ⟨l, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)).trans he₂.symm)
          · intro j
            simpa only [S', Finset.mem_filter, Finset.mem_univ, true_and] using hload j.val
          · rfl
        _ = _ := by simp_rw [hsq]

theorem read_two {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (w : ∀ i, Ω i → ℝ)
    (hw : ∀ i, (∀ x, 0 ≤ w i x) ∧ ∑ x, w i x = 1)
    (E : J → (∀ i, Ω i) → Bool) (S : J → Finset ι)
    (hE : ∀ j x y, (∀ i ∈ S j, x i = y i) → E j x = E j y)
    (hS : ∀ i, (Finset.univ.filter (fun j => i ∈ S j)).card ≤ 2) :
    (eventMass w (fun x => decide (∀ j, E j x = true)))^2 ≤ ∏ j, eventMass w (E j) := by
  classical
  let f (j : J) (x : ∀ i, Ω i) : ℝ := if E j x then 1 else 0
  have hdep (j : J) (x y : ∀ i, Ω i) (hxy : ∀ i ∈ S j, x i = y i) :
      f j x = f j y := by simp [f, hE j x y hxy]
  have h := read_two_functions w hw f (fun j x => by simp only [f]; split_ifs <;> norm_num) S hdep hS
  have hleft : expectation w (fun x => ∏ j, f j x) =
      eventMass w (fun x => decide (∀ j, E j x = true)) := by
    unfold expectation eventMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : ∀ j, E j x = true
    · have hp : (∏ j, f j x) = 1 := Finset.prod_eq_one fun j _ => by simp [f, he j]
      simp [he, hp]
    · obtain ⟨j, hj⟩ := not_forall.mp he
      have hp : (∏ j, f j x) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hj])
      simp [he, hp]
  have hright (j : J) : expectation w (fun x => (f j x)^2) = eventMass w (E j) := by
    unfold expectation eventMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : E j x = true <;> simp [f, he]
  have hprob (e : (∀ i, Ω i) → Bool) : 0 ≤ eventMass w e := by
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact Finset.prod_nonneg fun i _ => (hw i).1 _
    · exact le_rfl
  rw [hleft] at h
  simp_rw [hright] at h
  have hp := pow_le_pow_left₀ (hprob _) h 2
  rw [← Finset.prod_pow] at hp
  simpa only [Real.sq_sqrt (hprob _)] using hp

theorem cyclic_loss_bound {m k : ℕ} (likelihood : Fin k → ℝ)
    (pairs : Fin m → Fin k → ℝ) (weights : Fin m → ℝ)
    (hl : ∀ j, 0 < likelihood j) (hp : ∀ i j, 0 < pairs i j)
    (hc : ∀ j, (likelihood j)^2 ≤ ∏ i, pairs i j)
    (hw : ∀ i, weights i ≤ ∑ j, -Real.log (pairs i j)) :
    (∑ i, weights i) ≤ 2 * ∑ j, -Real.log (likelihood j) := by
  calc
    _ ≤ ∑ i, ∑ j, -Real.log (pairs i j) := Finset.sum_le_sum fun i _ => hw i
    _ = ∑ j, ∑ i, -Real.log (pairs i j) := Finset.sum_comm
    _ ≤ ∑ j, 2 * -Real.log (likelihood j) := by
      apply Finset.sum_le_sum
      intro j _
      have h := Real.log_le_log (pow_pos (hl j) 2) (hc j)
      rw [Real.log_pow, Real.log_prod (fun i _ => (hp i j).ne')] at h
      rw [Finset.sum_neg_distrib]
      norm_num at h
      linarith
    _ = _ := by rw [Finset.mul_sum]

theorem drop_heaviest_factor {m : ℕ} (hm : 0 < m) (weights : Fin m → ℝ) :
    ∃ e : Fin m, (∑ i ∈ Finset.univ.erase e, weights i) ≤
      (1 - 1 / (m : ℝ)) * ∑ i, weights i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨e, he, hemax⟩ := Finset.exists_max_image _ weights hne
  have hd : (∑ i, weights i) ≤ (m : ℝ) * weights e := calc
    _ ≤ ∑ i : Fin m, weights e := Finset.sum_le_sum hemax
    _ = _ := by simp [nsmul_eq_mul]
  have havg : (∑ i, weights i) / (m : ℝ) ≤ weights e :=
    (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by rwa [mul_comm])
  refine ⟨e, ?_⟩
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  have heq := Finset.sum_erase_add (s := Finset.univ) weights he
  linarith

theorem cyclic_likelihood_factor {m k : ℕ} (hm : 2 ≤ m) (likelihood : Fin k → ℝ)
    (pairs : Fin m → Fin k → ℝ) (weights : Fin m → ℝ)
    (chosenCost rootCost : ℝ) (hroot : 0 ≤ rootCost)
    (hl : ∀ j, 0 < likelihood j) (hp : ∀ i j, 0 < pairs i j)
    (hc : ∀ j, (likelihood j)^2 ≤ ∏ i, pairs i j)
    (hw : ∀ i, weights i ≤ ∑ j, -Real.log (pairs i j))
    (hpath : ∀ e, chosenCost ≤ ∑ i ∈ Finset.univ.erase e, weights i) :
    chosenCost ≤ factor m * (∑ j, -Real.log (likelihood j)) ∧
      chosenCost + rootCost ≤ factor m * ((∑ j, -Real.log (likelihood j)) + rootCost) := by
  have hmreal : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hhalf : 1 / (m : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hscale : 0 ≤ 1 - 1 / (m : ℝ) := by linarith
  have hfactor : 1 ≤ factor m := by unfold factor; linarith
  obtain ⟨e, he⟩ := drop_heaviest_factor (by omega : 0 < m) weights
  have hmain := calc
    chosenCost ≤ ∑ i ∈ Finset.univ.erase e, weights i := hpath e
    _ ≤ (1 - 1 / (m : ℝ)) * ∑ i, weights i := he
    _ ≤ (1 - 1 / (m : ℝ)) * (2 * ∑ j, -Real.log (likelihood j)) :=
      mul_le_mul_of_nonneg_left (cyclic_loss_bound likelihood pairs weights hl hp hc hw) hscale
    _ = factor m * (∑ j, -Real.log (likelihood j)) := by unfold factor; ring
  refine ⟨hmain, ?_⟩
  have hroot' := mul_le_mul_of_nonneg_right hfactor hroot
  rw [one_mul] at hroot'
  rw [mul_add]
  exact add_le_add hmain hroot'

theorem forced_internal_likelihood {m n r : ℕ}
    (T : Phylogeny m n) (p : Fin n → ℝ) (x : Fin m → Fin r) (assignment : Fin n → Fin r)
    (hleaf : ∀ i, assignment (T.leaf i) = x i)
    (hforced : ∀ y : Fin n → Fin r, (∀ i, y (T.leaf i) = x i) → y ≠ assignment →
      ∃ v, v ≠ T.tree.root ∧ p v = 0 ∧ y (T.tree.parent v) ≠ y v) :
    modifiedProbability T p x =
      ∏ v ∈ Finset.univ.erase T.tree.root,
        transition (p v) (assignment (T.tree.parent v)) (assignment v) := by
  classical
  unfold modifiedProbability
  rw [Finset.sum_eq_single assignment]
  · exact ite_eq_left hleaf
  · intro y _ hne
    by_cases h : ∀ i, y (T.leaf i) = x i
    · rw [ite_eq_left h]
      obtain ⟨v, hroot, hz, hdiff⟩ := hforced y h hne
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hroot, Finset.mem_univ _⟩)
      simp [transition, hz, hdiff]
    · exact ite_eq_right h
  · simp

end

end LikelihoodMST
