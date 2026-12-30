module

public import CalibratedGap.PolyDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

lemma productDiff {x y u v : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : |x*u - y*v| ≤ |x-y| + |u-v| := by
  rw [show x*u - y*v = (x-y)*v+x*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hv.1,abs_of_nonneg hx.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hv.2)
    (mul_le_of_le_one_left (abs_nonneg _) hx.2)

lemma powerDiff {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : |x^n-y^n| ≤ (n:ℝ)*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact (productDiff hx ⟨pow_nonneg hy.1 n,pow_le_one₀ hy.1 hy.2⟩).trans
      (add_le_add le_rfl ih)

variable {d : ℕ}

lemma termDiff {x y : Fin d → ℝ} (hx : Cube x) (hy : Cube y)
    {δ : ℝ} (h : ∀ j, |x j - y j| ≤ δ) (e : Fin d → ℕ) (s : Finset (Fin d)) :
    |(∏ j ∈ s, x j ^ e j) - (∏ j ∈ s, y j ^ e j)| ≤ (∑ j ∈ s, (e j : ℝ)) * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi, add_mul]
    have hv : ∀ j, y j ^ e j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
      ⟨pow_nonneg (hy j).1 _, pow_le_one₀ (hy j).1 (hy j).2⟩
    apply le_trans (productDiff ⟨pow_nonneg (hx i).1 _, pow_le_one₀ (hx i).1 (hx i).2⟩
      ⟨prod_nonneg (fun j _ => (hv j).1),prod_le_one₀ (fun j _ => (hv j).1) (fun j _ => (hv j).2)⟩)
    exact add_le_add ((powerDiff (hx i) (hy i) _).trans
      (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))) ih

/-- `lem:regularity` The coefficient modulus bounds the change on the unit cube in maximum norm. -/
theorem polyDiff (P : Coeff d) {x y : Fin d → ℝ} (hx : Cube x) (hy : Cube y)
    {δ : ℝ} (h : ∀ j, |x j - y j| ≤ δ) : |eval P x - eval P y| ≤ modulus P * δ := by
  simp only [eval,modulus,Finsupp.sum,← sum_sub_distrib,sum_mul]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply sum_le_sum
  intro e _
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (termDiff hx hy h e univ) (abs_nonneg _)

lemma gridInside {k : ℕ} (hk : 0 < k) (g : Fin d → Fin (k+1)) : Cube (gridPoint g) := by
  intro j
  unfold gridPoint
  exact ⟨by positivity, (div_le_one (by positivity : 0 < (k:ℝ))).mpr
    (by exact_mod_cast Nat.le_of_lt_succ (g j).isLt)⟩

lemma nearest {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i : Fin (k+1), |x - (i.val : ℝ)/k| ≤ 1/(2*(k:ℝ)) := by
  have hk' : 0 < (k : ℝ) := by positivity
  let y := (k:ℝ)*x + 1/2
  have hy : 0 ≤ y := add_nonneg (mul_nonneg hk'.le hx.1) (by norm_num)
  have hl : ⌊y⌋₊ < k+1 := by
    apply (Nat.floor_lt hy).mpr
    unfold y
    push_cast
    linarith [mul_le_of_le_one_right hk'.le hx.2]
  refine ⟨⟨⌊y⌋₊,hl⟩,?_⟩
  have h := Nat.floor_le hy
  have h' := Nat.lt_floor_add_one y
  dsimp only
  generalize ⌊y⌋₊ = n at h h' ⊢
  unfold y at h h'
  rw [abs_sub_le_iff]
  constructor <;> field_simp <;> linarith

/-- `thm:grid` Every upper bound on the grid gives a certified bound throughout the cube. -/
theorem grid_upper_bound {d k : ℕ} (hk : 0 < k) (P : Coeff d)
    (x : Fin d → ℝ) (hx : Cube x) (M : ℝ)
    (hM : ∀ g : Fin d → Fin (k + 1),
      eval P (fun j => ((g j).val : ℝ) / (k : ℝ)) ≤ M) :
    eval P x ≤ M + modulus P / (2 * (k : ℝ)) := by
  choose g hg using fun j => nearest hk (x := x j) (hx j)
  have he := polyDiff P hx (gridInside hk g) (δ := 1/(2*(k:ℝ))) hg
  rw [← mul_div_assoc,mul_one] at he
  linarith [(abs_le.mp he).2,hM g, show eval P (gridPoint g) =
    eval P (fun j => ((g j).val : ℝ) / (k : ℝ)) from rfl]

/-- `thm:grid` Across a finite topology set the certified maximum exceeds the supremum by at most the largest correction. -/
theorem gridSandwich {S : Type} [Fintype S] [Nonempty S]
    {k : ℕ} (hk : 0 < k) (P : S → Coeff d) {ε : ℝ}
    (hε : ∀ s, modulus (P s)/(2*(k:ℝ)) ≤ ε) :
    ∃ z : S × (Fin d → Fin (k+1)),
      let U := eval (P z.1) (gridPoint z.2) + modulus (P z.1)/(2*(k:ℝ))
      (∀ s x, Cube x → eval (P s) x ≤ U) ∧
      ∀ V : ℝ, (∀ s x, Cube x → eval (P s) x ≤ V) → U ≤ V + ε := by
  let F := fun z : S × (Fin d → Fin (k+1)) =>
    eval (P z.1) (gridPoint z.2) + modulus (P z.1)/(2*(k:ℝ))
  obtain ⟨z,_,hz⟩ := exists_max_image univ F univ_nonempty
  refine ⟨z, ?_, ?_⟩
  · intro s x hx
    obtain ⟨g,_,hg⟩ := exists_max_image univ (fun g : Fin d → Fin (k+1) =>
      eval (P s) (gridPoint g)) univ_nonempty
    exact (grid_upper_bound hk (P s) x hx _ (fun g => hg g (mem_univ _))).trans
      (hz (s,g) (mem_univ _))
  · intro V hV
    exact add_le_add (hV _ _ (gridInside hk _)) (hε _)

/-- `thm:grid` A common finite grid resolution attains any prescribed positive uniform tolerance. -/
theorem gridAccuracy {S : Type} [Fintype S] [Nonempty S] (P : S → Coeff d)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, n ≤ k → ∀ s, modulus (P s)/(2*(k:ℝ)) ≤ ε := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun s => modulus (P s)) univ_nonempty
  obtain ⟨n,hn⟩ := exists_nat_gt (modulus (P s)/(2*ε))
  refine ⟨n+1, Nat.zero_lt_succ _,?_⟩
  intro k hk i
  have hk' : 0 < k := by omega
  have hn' : (n:ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
  rw [div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))]
  apply (hs i (mem_univ _)).trans
  have := (div_lt_iff₀ (by positivity : 0 < 2*ε)).mp (lt_of_lt_of_le hn hn')
  linarith

end CalibratedGap
