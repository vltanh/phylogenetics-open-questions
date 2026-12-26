module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Finset

namespace QuartetReplicationChallenge

noncomputable def energy {Ω : Type*} [finiteΩ : Fintype Ω] (p x : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * (x ω) ^ 2

noncomputable def mean {Ω : Type*} [finiteΩ : Fintype Ω] (p x : Ω → ℝ) : ℝ :=
  ∑ ω, p ω * x ω

noncomputable def totalWeight {I : Type*} [finiteI : Fintype I] (w : I → ℝ) : ℝ :=
  ∑ i, w i

noncomputable def weightSquares {I : Type*} [finiteI : Fintype I] (w : I → ℝ) : ℝ :=
  ∑ i, (w i) ^ 2

noncomputable def weightedScore {I Ω : Type*} [finiteI : Fintype I]
    (w : I → ℝ) (x : I → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, w i * x i ω

noncomputable def mixtureMass {K Ω : Type*} (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) :
    Sum K Ω → ℝ
  | .inl k => r * p k
  | .inr ω => (1 - r) * q ω

def mixtureScore {I K Ω : Type*} (f : K → ℝ) (x : I → Ω → ℝ) (i : I) :
    Sum K Ω → ℝ
  | .inl k => f k
  | .inr ω => x i ω

/-- The exponential moment contributed by holding times at 3,...,n+2 lineages. -/
noncomputable def kingmanMGF : ℕ → ℝ
  | 0 => 1
  | n + 1 => kingmanMGF n *
      (((n : ℝ) + 3) * ((n : ℝ) + 2) / (((n : ℝ) + 1) * ((n : ℝ) + 4)))

noncomputable def stemSuccess (b : Fin 4 → ℝ) : ℝ := ∏ i, (1 - b i)

def quartet (m : ℕ) (j : Fin m) : Finset (Fin 4 × Fin m) :=
  Finset.univ ×ˢ {j}

inductive BTree (α : Type*) where
  | leaf : α → BTree α
  | branch : BTree α → BTree α → BTree α
deriving DecidableEq

def BTree.map {α β : Type*} (f : α → β) : BTree α → BTree β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (l.map f) (r.map f)

def BTree.graft {α β : Type*} (g : α → BTree β) : BTree α → BTree β
  | .leaf a => g a
  | .branch l r => .branch (l.graft g) (r.graft g)

def joinTrees {α : Type*} : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.branch l r)

def BTree.prune {α : Type*} (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .branch l r => joinTrees (l.prune keep) (r.prune keep)

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

theorem energy_nonneg (p x : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ energy p x := by
  exact sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)

theorem weighted_square_le (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * (x i) ^ 2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  intro i _
  apply le_of_eq
  ring

theorem weighted_gap_identity (w x : I → ℝ) :
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
      2 * ((∑ i, w i) * (∑ i, w i * (x i) ^ 2) - (∑ i, w i * x i) ^ 2) := by
  calc
    (∑ i, ∑ j, w i * w j * (x i - x j) ^ 2) =
        ∑ i, ∑ j, ((w i * (x i) ^ 2) * w j +
          w i * (w j * (x j) ^ 2) - 2 * ((w i * x i) * (w j * x j))) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = (∑ i, w i * (x i) ^ 2) * (∑ j, w j) +
        (∑ i, w i) * (∑ j, w j * (x j) ^ 2) -
          2 * ((∑ i, w i * x i) * (∑ j, w j * x j)) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    _ = _ := by ring

theorem weighted_square_lt (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i j : I) (hi : 0 < w i) (hj : 0 < w j) (hne : x i ≠ x j) :
    (∑ k, w k * x k) ^ 2 < (∑ k, w k) * ∑ k, w k * (x k) ^ 2 := by
  have hnn : ∀ a b, 0 ≤ w a * w b * (x a - x b) ^ 2 :=
    fun a b => mul_nonneg (mul_nonneg (hw a) (hw b)) (sq_nonneg _)
  have hij : 0 < w i * w j * (x i - x j) ^ 2 :=
    mul_pos (mul_pos hi hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hinner : w i * w j * (x i - x j) ^ 2 ≤ ∑ b, w i * w b * (x i - x b) ^ 2 :=
    single_le_sum (fun b _ => hnn i b) (mem_univ j)
  have houter : (∑ b, w i * w b * (x i - x b) ^ 2) ≤
      ∑ a, ∑ b, w a * w b * (x a - x b) ^ 2 :=
    single_le_sum (fun a _ => sum_nonneg fun b _ => hnn a b) (mem_univ i)
  have hpos := lt_of_lt_of_le hij (hinner.trans houter)
  rw [weighted_gap_identity] at hpos
  linarith

theorem weighted_energy_le (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) :
    energy p (weightedScore w x) ≤ (totalWeight w) ^ 2 * v := by
  calc
    energy p (weightedScore w x) ≤
        ∑ ω, p ω * ((∑ i, w i) * ∑ i, w i * (x i ω) ^ 2) := by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (weighted_square_le w (fun i => x i ω) hw) (hp ω)
    _ = (∑ i, w i) * ∑ i, w i * energy p (x i) := by
      let W : ℝ := ∑ j, w j
      change (∑ ω, p ω * (W * ∑ j, w j * (x j ω) ^ 2)) =
        W * ∑ j, w j * energy p (x j)
      calc
        _ = W * ∑ ω, ∑ j, w j * (p ω * (x j ω) ^ 2) := by
          conv_rhs => rw [mul_sum]
          apply sum_congr rfl
          intro ω _
          calc
            _ = W * (p ω * ∑ j, w j * (x j ω) ^ 2) := by ring
            _ = _ := by
              rw [mul_sum]
              congr 1
              apply sum_congr rfl
              intro j _
              ring
        _ = _ := by
          rw [sum_comm]
          simp only [energy, mul_sum]

    _ = (totalWeight w) ^ 2 * v := by
      simp only [hm, totalWeight, ← sum_mul]
      ring

theorem weighted_energy_lt (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy p (x i) = v) (ω₀ : Ω) (i j : I)
    (hp₀ : 0 < p ω₀) (hi : 0 < w i) (hj : 0 < w j)
    (hne : x i ω₀ ≠ x j ω₀) :
    energy p (weightedScore w x) < (totalWeight w) ^ 2 * v := by
  have hsum : energy p (weightedScore w x) <
      ∑ ω, p ω * ((∑ k, w k) * ∑ k, w k * (x k ω) ^ 2) := by
    apply sum_lt_sum
    · intro ω _
      exact mul_le_mul_of_nonneg_left
        (weighted_square_le w (fun k => x k ω) hw) (hp ω)
    · refine ⟨ω₀, mem_univ _, ?_⟩
      exact mul_lt_mul_of_pos_left
        (weighted_square_lt w (fun k => x k ω₀) hw i j hi hj hne) hp₀
  have heq : (∑ ω, p ω * ((∑ k, w k) * ∑ k, w k * (x k ω) ^ 2)) =
      (totalWeight w) ^ 2 * v := by
    calc
      _ = (∑ k, w k) * ∑ k, w k * energy p (x k) := by
        let W : ℝ := ∑ j, w j
        change (∑ ω, p ω * (W * ∑ j, w j * (x j ω) ^ 2)) =
          W * ∑ j, w j * energy p (x j)
        calc
          _ = W * ∑ ω, ∑ j, w j * (p ω * (x j ω) ^ 2) := by
            conv_rhs => rw [mul_sum]
            apply sum_congr rfl
            intro ω _
            calc
              _ = W * (p ω * ∑ j, w j * (x j ω) ^ 2) := by ring
              _ = _ := by
                rw [mul_sum]
                congr 1
                apply sum_congr rfl
                intro j _
                ring
          _ = _ := by
            rw [sum_comm]
            simp only [energy, mul_sum]
      _ = _ := by
        simp only [hm, totalWeight, ← sum_mul]
        ring
  exact heq ▸ hsum

theorem weighted_mean (p : Ω → ℝ) (w : I → ℝ) (x : I → Ω → ℝ)
    (hx : ∀ i, mean p (x i) = 0) : mean p (weightedScore w x) = 0 := by
  simp only [mean, weightedScore, mul_sum]
  rw [sum_comm]
  calc
    (∑ i, ∑ ω, p ω * (w i * x i ω)) = ∑ i, w i * mean p (x i) := by
      apply sum_congr rfl
      intro i _
      simp only [mean, mul_sum]
      apply sum_congr rfl
      intro ω _
      ring
    _ = 0 := by simp [hx]

theorem mixture_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) :
    energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) =
      r * (totalWeight w) ^ 2 * energy p f +
        (1 - r) * energy q (weightedScore w x) := by
  simp only [energy, Fintype.sum_sum_type, mixtureMass, weightedScore, mixtureScore]
  congr 1
  · calc
      (∑ k, r * p k * (∑ i, w i * f k) ^ 2) =
          ∑ k, (r * (totalWeight w) ^ 2) * (p k * (f k) ^ 2) := by
        apply sum_congr rfl
        intro k _
        rw [← sum_mul]
        unfold totalWeight
        ring
      _ = _ := by rw [← mul_sum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro ω _
    ring

theorem mixture_lower (r : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hq : ∀ ω, 0 ≤ q ω) :
    r * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  rw [mixture_energy]
  have h := mul_nonneg (sub_nonneg.mpr hr) (energy_nonneg q (weightedScore w x) hq)
  linarith

theorem uniform_near_maximum (r ε : ℝ) (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (hr : r ≤ 1) (hε : 1 - ε ≤ r)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    (1 - ε) * (totalWeight w) ^ 2 * energy p f ≤
      energy (mixtureMass r p q) (weightedScore w (mixtureScore f x)) := by
  have hv := energy_nonneg p f hp
  have h1 : (1 - ε) * (totalWeight w) ^ 2 * energy p f ≤
      r * (totalWeight w) ^ 2 * energy p f := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hε (sq_nonneg _)) hv
  exact h1.trans (mixture_lower r p q w f x hr hq)

theorem equal_weight_ratio (m : ℕ) (hm : 0 < m) :
    (totalWeight (fun _ : Fin m => (1 : ℝ))) ^ 2 /
      weightSquares (fun _ : Fin m => (1 : ℝ)) = m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp [totalWeight, weightSquares, pow_two, hm0]

theorem inflation_bounds (A W S v r : ℝ) (hv : 0 < v) (hS : 0 < S)
    (hl : r * W ^ 2 * v ≤ A) (hu : A ≤ W ^ 2 * v) :
    r * (W ^ 2 / S) ≤ A / (v * S) ∧ A / (v * S) ≤ W ^ 2 / S := by
  have hv0 := ne_of_gt hv
  have hS0 := ne_of_gt hS
  constructor
  · apply (le_div_iff₀ (mul_pos hv hS)).2
    convert hl using 1
    field_simp
  · apply (div_le_iff₀ (mul_pos hv hS)).2
    convert hu using 1
    field_simp

theorem kingmanMGF_closed (n : ℕ) : kingmanMGF n = 3 * ((n : ℝ) + 1) / ((n : ℝ) + 3) := by
  induction n with
  | zero => norm_num [kingmanMGF]
  | succ n ih =>
    rw [kingmanMGF, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (n : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring

theorem kingmanMGF_lt_three (n : ℕ) : kingmanMGF n < 3 := by
  rw [kingmanMGF_closed]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)).2
  linarith

theorem kingmanMGF_nonneg (n : ℕ) : 0 ≤ kingmanMGF n := by
  rw [kingmanMGF_closed]
  positivity

/-- The conditional survival probability after the final exponential waiting time. -/

theorem conditional_survival_bound (s T : ℝ) :
    min 1 (Real.exp (s - T)) ≤ Real.exp (-T) * Real.exp s := by
  calc
    min 1 (Real.exp (s - T)) ≤ Real.exp (s - T) := min_le_right _ _
    _ = Real.exp (-T) * Real.exp s := by rw [← Real.exp_add]; congr 1; ring

/-- This arithmetic lemma applies after integrating the preceding conditional bound. -/

theorem finite_stem_tail (n : ℕ) (T b : ℝ)
    (hb : b ≤ Real.exp (-T) * kingmanMGF n) : b ≤ 3 * Real.exp (-T) := by
  have h := mul_le_mul_of_nonneg_left (le_of_lt (kingmanMGF_lt_three n))
    (le_of_lt (Real.exp_pos (-T)))
  nlinarith

theorem four_stems (b : Fin 4 → ℝ) (T r : ℝ)
    (hb : ∀ i, b i ≤ 3 * Real.exp (-T)) (hr : 1 - ∑ i, b i ≤ r) :
    1 - 12 * Real.exp (-T) ≤ r := by
  have hsum : (∑ i, b i) ≤ 12 * Real.exp (-T) := by
    calc
      (∑ i, b i) ≤ ∑ _ : Fin 4, 3 * Real.exp (-T) := sum_le_sum fun i _ => hb i
      _ = _ := by simp; ring
  linarith

theorem explicit_stem_length (ε : ℝ) (hε : 0 < ε) :
    12 * Real.exp (-Real.log (12 / ε)) = ε := by
  have hratio : (0 : ℝ) < 12 / ε := div_pos (by norm_num) hε
  rw [Real.exp_neg, Real.exp_log hratio]
  field_simp

theorem quartet_card (m : ℕ) (j : Fin m) : (quartet m j).card = 4 := by
  simp [quartet]

theorem quartet_disjoint (m : ℕ) (j k : Fin m) (hjk : j ≠ k) :
    Disjoint (quartet m j) (quartet m k) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have haj : a.2 = j := by simpa using (Finset.mem_product.mp ha).2
  have hak : a.2 = k := by simpa using (Finset.mem_product.mp hb).2
  exact hjk (haj.symm.trans hak)

theorem prune_graft {α β : Type*} (t : BTree α) (g : α → BTree β)
    (keep : β → Bool) (select : α → β)
    (hg : ∀ a, (g a).prune keep = some (.leaf (select a))) :
    (t.graft g).prune keep = some (t.map select) := by
  induction t with
  | leaf a => exact hg a
  | branch l r hl hr => simp [BTree.graft, BTree.prune, BTree.map, hl, hr, joinTrees]

theorem product_success_lower {J : Type*} (s : Finset J) (b : J → ℝ)
    (hb0 : ∀ j ∈ s, 0 ≤ b j) (hb1 : ∀ j ∈ s, b j ≤ 1) :
    1 - ∑ j ∈ s, b j ≤ ∏ j ∈ s, (1 - b j) := by
  classical
  revert hb0 hb1
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a s ha ih =>
    intro hb0 hb1
    have ha0 := hb0 a (mem_insert_self a s)
    have ha1 := hb1 a (mem_insert_self a s)
    have hs0 : ∀ j ∈ s, 0 ≤ b j := fun j hj => hb0 j (mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, b j ≤ 1 := fun j hj => hb1 j (mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, b j := sum_nonneg hs0
    have hmul := mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr ha1)
    rw [sum_insert ha, prod_insert ha]
    nlinarith [mul_nonneg ha0 hsum]

theorem stemSuccess_bounds (b : Fin 4 → ℝ) (hb0 : ∀ i, 0 ≤ b i)
    (hb1 : ∀ i, b i ≤ 1) :
    0 ≤ stemSuccess b ∧ stemSuccess b ≤ 1 ∧ 1 - ∑ i, b i ≤ stemSuccess b := by
  refine ⟨prod_nonneg fun i _ => sub_nonneg.mpr (hb1 i), ?_, ?_⟩
  · exact prod_le_one₀ (fun i _ => sub_nonneg.mpr (hb1 i)) (fun i _ => by linarith [hb0 i])
  · exact product_success_lower univ b (fun i _ => hb0 i) (fun i _ => hb1 i)

theorem four_stem_weighted_bounds (b : Fin 4 → ℝ) (n : Fin 4 → ℕ) (T : ℝ)
    (p : K → ℝ) (q : Ω → ℝ) (w : I → ℝ) (f : K → ℝ) (x : I → Ω → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hbt : ∀ i, b i ≤ Real.exp (-T) * kingmanMGF (n i))
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ i, energy q (x i) = energy p f) :
    (1 - 12 * Real.exp (-T)) * (totalWeight w) ^ 2 * energy p f ≤
        energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ∧
      energy (mixtureMass (stemSuccess b) p q) (weightedScore w (mixtureScore f x)) ≤
        (totalWeight w) ^ 2 * energy p f := by
  have hb := stemSuccess_bounds b hb0 hb1
  have hclose := four_stems b T (stemSuccess b)
    (fun i => finite_stem_tail (n i) T (b i) (hbt i)) hb.2.2
  constructor
  · exact uniform_near_maximum (stemSuccess b) (12 * Real.exp (-T)) p q w f x
      hb.2.1 hclose hp hq
  · have hmix : ∀ z, 0 ≤ mixtureMass (stemSuccess b) p q z := by
      intro z
      cases z with
      | inl k => exact mul_nonneg hb.1 (hp k)
      | inr ω => exact mul_nonneg (sub_nonneg.mpr hb.2.1) (hq ω)
    apply weighted_energy_le _ w _ _ hmix hw
    intro i
    have heq : energy (mixtureMass (stemSuccess b) p q) (mixtureScore f x i) =
        stemSuccess b * energy p f + (1 - stemSuccess b) * energy q (x i) := by
      simp only [energy, Fintype.sum_sum_type, mixtureMass, mixtureScore, mul_assoc, ← mul_sum]
    rw [heq, hm]
    ring

omit finiteK finiteΩ in theorem mixture_mass_nonneg (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : ∀ k, 0 ≤ p k) (hq : ∀ ω, 0 ≤ q ω) :
    ∀ z, 0 ≤ mixtureMass r p q z := by
  intro z
  cases z with
  | inl k => exact mul_nonneg hr0 (hp k)
  | inr ω => exact mul_nonneg (sub_nonneg.mpr hr1) (hq ω)

theorem mixture_mass_one (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (hp : ∑ k, p k = 1) (hq : ∑ ω, q ω = 1) :
    (∑ z, mixtureMass r p q z) = 1 := by
  simp only [Fintype.sum_sum_type, mixtureMass, ← mul_sum, hp, hq]
  ring

omit finiteI in theorem mixture_coordinate_energy (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ) (v : ℝ)
    (hp : energy p f = v) (hx : ∀ i, energy q (x i) = v) (i : I) :
    energy (mixtureMass r p q) (mixtureScore f x i) = v := by
  have h : energy (mixtureMass r p q) (mixtureScore f x i) =
      r * energy p f + (1 - r) * energy q (x i) := by
    simp only [energy, Fintype.sum_sum_type, mixtureMass, mixtureScore, mul_assoc, ← mul_sum]
  rw [h, hp, hx]
  ring

omit finiteI in theorem mixture_coordinate_mean (r : ℝ) (p : K → ℝ) (q : Ω → ℝ)
    (f : K → ℝ) (x : I → Ω → ℝ)
    (hp : mean p f = 0) (hx : ∀ i, mean q (x i) = 0) (i : I) :
    mean (mixtureMass r p q) (mixtureScore f x i) = 0 := by
  have h : mean (mixtureMass r p q) (mixtureScore f x i) =
      r * mean p f + (1 - r) * mean q (x i) := by
    simp only [mean, Fintype.sum_sum_type, mixtureMass, mixtureScore, mul_assoc, ← mul_sum]
  rw [h, hp, hx]
  ring

theorem test_mixture_error (r a b : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |(r * a + (1 - r) * b) - a| ≤ 1 - r := by
  have hnonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hl := mul_le_mul_of_nonneg_left (show -1 ≤ b - a by linarith) hnonneg
  have hu := mul_le_mul_of_nonneg_left (show b - a ≤ 1 by linarith) hnonneg
  apply abs_le.mpr
  constructor <;> nlinarith

theorem simultaneous_coupling (ε : ℝ) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (L : ℕ) :
    1 - (L : ℝ) * ε ≤ (1 - ε) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hε1)
    have hcross : 0 ≤ (L : ℝ) * ε ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    rw [pow_succ]
    push_cast
    nlinarith

theorem replicated_log_score (w : I → ℝ) (counts : K → ℝ) (logp : K → ℝ) :
    (∑ i, w i * ∑ k, counts k * logp k) =
      totalWeight w * ∑ k, counts k * logp k := by
  exact (sum_mul ..).symm

theorem replicated_contrast (W l₀ l₁ : ℝ) :
    2 * (W * l₁ - W * l₀) = W * (2 * (l₁ - l₀)) := by ring

theorem effective_replication_bound (V W v r : ℝ) (hV : 0 < V)
    (hr : 0 < r) (hbound : r * W ^ 2 * v ≤ V) :
    W ^ 2 * v / V ≤ 1 / r := by
  apply (div_le_div_iff₀ hV hr).2
  nlinarith

end QuartetReplicationChallenge
