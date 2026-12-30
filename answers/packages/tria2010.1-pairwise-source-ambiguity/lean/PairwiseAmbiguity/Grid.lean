module

public import PairwiseAmbiguity.Round

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical
open Filter Real

variable {I J : Type} [Fintype I]

private theorem grid_family (p : I → ℝ) (hp : law p) (a : I) (m : ℕ)
    (hm : 1 ≤ √(m : ℝ)) :
    ∃ z : Grid a m → I → ℤ, Function.Injective z ∧
      (∀ k, ∑ i, z k i = (m : ℤ)) ∧
      ∀ k i, |(z k i : ℝ) - m * p i| ≤ ((Fintype.card I : ℝ) + 1) * √m := by
  let r (k : Grid a m) (i : I) : ℤ :=
    if h : i = a then 0 else ⌊(m : ℝ) * p i⌋ + (k ⟨i,h⟩).val
  let z (k : Grid a m) (i : I) := r k i + if i = a then (m : ℤ) - ∑ i, r k i else 0
  have total (k) : ∑ i, z k i = m := by simp [z, sum_add_distrib]
  refine ⟨z,?_,total,fun k i => ?_⟩
  · intro k l he
    funext j
    have hx := congrFun he j.val
    simp [z,r,j.property] at hx
    exact Fin.ext hx
  let e (j : I) := (z k j : ℝ) - m * p j
  have small (j) (hj : j ≠ a) : |e j| ≤ √(m : ℝ) := by
    have hk : (((k ⟨j,hj⟩).val : ℕ) : ℝ) < √(m : ℝ) :=
      Nat.lt_ceil.mp (k ⟨j,hj⟩).isLt
    simp only [e,z,r,hj,↓reduceDIte,↓reduceIte,Int.cast_zero,add_zero,Int.cast_add,Int.cast_natCast]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le ((m : ℝ) * p j), Int.lt_floor_add_one ((m : ℝ) * p j),
      Nat.cast_nonneg (α := ℝ) (k ⟨j,hj⟩).val]
  by_cases hi : i = a
  · subst i
    have hz : ∑ j, e j = 0 := by
      simp only [e,sum_sub_distrib,← Int.cast_sum,total,Int.cast_natCast,← mul_sum,hp.2,mul_one,sub_self]
    rw [← sum_erase_add _ _ (mem_univ a)] at hz
    change |e a| ≤ _
    rw [show e a = -(∑ j ∈ univ.erase a, e j) by linarith, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ univ.erase a, √(m : ℝ) :=
        sum_le_sum fun j hj => small j (mem_erase.mp hj).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have le : ((univ.erase a).card : ℝ) ≤ Fintype.card I := by
          exact_mod_cast card_le_univ (univ.erase a)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact (small i hi).trans (le_mul_of_one_le_left (by positivity) (by simp))

private theorem dominant_mean (p : I → ℝ) (hp : law p) (K : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ i, K * √(m : ℝ) < (m : ℝ) * p i := by
  apply eventually_all.mpr
  intro i
  obtain ⟨n,hn⟩ := exists_nat_gt ((K / p i)^2)
  filter_upwards [eventually_ge_atTop n] with m hm
  have hlt := hn.trans_le (Nat.cast_le.mpr hm)
  have h := sqrt_lt_sqrt (sq_nonneg _) hlt
  rw [sqrt_sq_eq_abs] at h
  have h' := (div_lt_iff₀ (hp.1 i)).mp ((le_abs_self _).trans_lt h)
  have hs : 0 < √(m : ℝ) := (abs_nonneg _).trans_lt h
  have he := mul_lt_mul_of_pos_right h' hs
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m),
    congrArg (fun x => x * p i) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m))]

private theorem to_histogram {T : Type} (p : I → ℝ) (K : ℝ) (m : ℕ)
    (hm : ∀ i, K * √(m : ℝ) < (m : ℝ) * p i)
    (z : T → I → ℤ) (hi : Function.Injective z) (ht : ∀ k, ∑ i, z k i = (m : ℤ))
    (hc : ∀ k i, |(z k i : ℝ) - m * p i| ≤ K * √m) :
    ∃ h : T → I → ℕ, Function.Injective h ∧ (∀ k, central p K m (h k)) ∧
      ∀ k i, (h k i : ℤ) = z k i := by
  have pos (k i) : 0 < z k i := by
    have : 0 < (z k i : ℝ) := by linarith [(abs_le.mp (hc k i)).1, hm i]
    exact_mod_cast this
  let h (k : T) (i : I) := (z k i).toNat
  have he (k i) : (h k i : ℤ) = z k i := Int.toNat_of_nonneg (pos k i).le
  refine ⟨h,?_,fun k => ⟨?_,fun i => ⟨?_,?_⟩⟩,he⟩
  · intro k l e
    apply hi
    funext i
    rw [← he,← he l,e]
  · apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    simp only [he,ht]
  · exact_mod_cast (he k i).symm ▸ pos k i
  · have hh : (h k i : ℝ) = z k i := by exact_mod_cast he k i
    rw [hh]
    exact hc k i

/-- `lem:grid` Construct injective central grids with matching feature totals. -/
theorem matched_histograms [Fintype J] (f : I → J → ℕ) (p q : I → ℝ)
    (hp : law p) (hq : law q) (hmean : featureMean f p = featureMean f q) (a : I) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∃ H G : Grid a m → I → ℕ,
      Function.Injective H ∧ Function.Injective G ∧
      ∀ k, central p K m (H k) ∧ central q K m (G k) ∧
        featureCount f (H k) = featureCount f (G k) := by
  obtain ⟨C,hC,hs⟩ := balanced_shift f p q hp hq hmean
  let B := (Fintype.card I : ℝ) + 1
  let K := B + C
  refine ⟨K,eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop 1, dominant_mean p hp K, dominant_mean q hq K]
    with m hm mp mq
  have hm' : 1 ≤ √(m : ℝ) := by
    simpa using Real.sqrt_le_sqrt (x := 1) (y := m) (by exact_mod_cast hm)
  obtain ⟨z,hz,ht,hc⟩ := grid_family p hp a m hm'
  obtain ⟨d,hd,hf,bd⟩ := hs m
  have hb (k i) : |(z k i : ℝ) - m * p i| ≤ K * √m :=
    (hc k i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
  obtain ⟨H,hH,cH,eH⟩ := to_histogram p K m mp z hz ht hb
  let y (k) (i : I) := z k i + d i
  have hy : Function.Injective y := by
    intro k l he
    exact hz (funext fun i => add_right_cancel (congrFun he i))
  have yt (k) : ∑ i, y k i = m := by rw [show (∑ i, y k i) = _ from sum_add_distrib,ht,hd,add_zero]
  have yc (k i) : |(y k i : ℝ) - m * q i| ≤ K * √m := by
    rw [show (y k i : ℝ) - m * q i =
      ((z k i : ℝ) - m * p i) + ((d i : ℝ) - m * (q i - p i)) by
      unfold y
      rw [Int.cast_add]
      ring]
    refine (abs_add_le _ _).trans ?_
    unfold K B
    rw [add_mul]
    exact add_le_add (hc k i) ((bd i).trans (le_mul_of_one_le_right hC hm'))
  obtain ⟨G,hG,cG,eG⟩ := to_histogram q K m mq y hy yt yc
  refine ⟨H,G,hH,hG,fun k => ⟨cH k,cG k,?_⟩⟩
  funext j
  apply Int.ofNat_inj.mp
  unfold featureCount
  simp only [Nat.cast_sum,Nat.cast_mul,eH,eG,y,add_mul,sum_add_distrib,hf,add_zero]

/-- `lem:grid` The size of the perturbation grid compensates for individual histogram mass. -/
theorem grid_size (a : I) (m : ℕ) :
    (Real.sqrt m)^Fintype.card I ≤ (Fintype.card (Grid a m) : ℝ) * Real.sqrt m := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  have hc : Fintype.card {i : I // i ≠ a} = Fintype.card I - 1 := by
    simp
  have hr : Fintype.card (Grid a m) = ⌈√(m : ℝ)⌉₊ ^ (Fintype.card I - 1) := by
    simp only [Grid,Fintype.card_fun,Fintype.card_fin,hc]
  rw [hr,Nat.cast_pow]
  calc
    _ = (√(m : ℝ))^(Fintype.card I - 1) * √m := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.le_ceil _) _) (by positivity)

end PairwiseAmbiguity
