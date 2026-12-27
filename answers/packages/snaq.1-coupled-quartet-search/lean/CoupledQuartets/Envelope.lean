module

public import CoupledQuartets.BoxModel
public import CoupledQuartets.FirstHit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v q : ℕ} {x y x' y' : Point v} (N : Network v)

lemma mass_bounds (hx : x ∈ unitCube v) (le : x ≤ x')
    (b : Bool) (s : QuartetState v) (a : Label → Slot) :
    0 ≤ allocationMass (realize N x) b s a ∧
      allocationMass (realize N x) b s a ≤ allocationMass (realize N x') b s a := by
  cases b
  · rw [independent_mass,independent_mass]
    have p (i : Label) : 0 ≤ localWeight (realize N x) s i (a i) := by
      unfold localWeight
      split
      · exact hx.1 (.inr (latest s,a i))
      · split;exact zero_le_one;exact le_rfl
    refine ⟨Finset.prod_nonneg (fun i _ => p i),Finset.prod_le_prod₀ (fun i _ => p i) ?_⟩
    intro i _
    unfold localWeight
    split
    · exact le (.inr (latest s,a i))
    · exact le_rfl
  · rw [common_alloc,common_alloc]
    constructor
    · exact Finset.sum_nonneg fun j _ => by split;exact hx.1 (.inr (latest s,j));exact le_rfl
    · exact Finset.sum_le_sum fun j _ => by split;exact le (.inr (latest s,j));exact le_rfl

lemma keep_bounds (hx : x ∈ unitCube v) (le : x ≤ x')
    (s : QuartetState v) (a : Label → Slot) (j : Slot) :
    0 ≤ keep (realize N x) s a j ∧ keep (realize N x) s a j ≤ keep (realize N x') s a j :=
  ⟨pow_nonneg (hx.1 (.inl (latest s,j))) _,
    pow_le_pow_left₀ (hx.1 (.inl (latest s,j))) (le (.inl (latest s,j))) _⟩

lemma hit_bounds (hy : y ∈ unitCube v) (hy' : y' ∈ unitCube v) (le : y' ≤ y)
    (s : QuartetState v) (a : Label → Slot) (j : Slot) (i : Resolution) :
    0 ≤ hit (realize N y) s a j i ∧ hit (realize N y) s a j i ≤ hit (realize N y') s a j i := by
  have hk : keep (realize N y) s a j ≤ 1 :=
    pow_le_one₀ (hy.1 (.inl (latest s,j))) (hy.2 (.inl (latest s,j)))
  unfold hit
  split
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (sub_le_sub_left (keep_bounds N hy' le s a j).2 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)⟩

lemma positive_product {a a' b b' : ℝ} (p : 0 ≤ a ∧ a ≤ a') (q : 0 ≤ b ∧ b ≤ b') :
    0 ≤ a * b ∧ a * b ≤ a' * b' :=
  ⟨mul_nonneg p.1 q.1,mul_le_mul p.2 q.2 q.1 (p.1.trans p.2)⟩

lemma positive_sum {a a' b b' : ℝ} (p : 0 ≤ a ∧ a ≤ a') (q : 0 ≤ b ∧ b ≤ b') :
    0 ≤ a + b ∧ a + b ≤ a' + b' :=
  ⟨add_nonneg p.1 q.1,add_le_add p.2 q.2⟩

lemma positive_terms {ι : Type} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ g i) :
    0 ≤ ∑ i, f i ∧ ∑ i, f i ≤ ∑ i, g i :=
  ⟨Finset.sum_nonneg fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

lemma envelope_monotone (b : Bool) (hx : x ∈ unitCube v)
    (hy : y ∈ unitCube v) (hy' : y' ∈ unitCube v) (lx : x ≤ x') (ly : y' ≤ y)
    (k : ℕ) (s : QuartetState v) (i : Resolution) :
    0 ≤ envelope N b x y k s i ∧ envelope N b x y k s i ≤ envelope N b x' y' k s i := by
  have pos : 0 ≤ (1:ℝ)/3 := div_nonneg zero_le_one (by norm_num)
  induction k generalizing s with
  | zero => exact ⟨pos,le_rfl⟩
  | succ k ih =>
    rw [envelope,envelope]
    split
    · exact ⟨pos,le_rfl⟩
    · apply positive_terms
      intro a
      have H := hit_bounds N hy hy' ly s a
      have K := keep_bounds N hx lx s a
      exact positive_product (mass_bounds N hx lx b s a)
        (positive_sum (positive_sum (H 0 i) (positive_product (K 0) (H 1 i)))
          (positive_product (positive_product (K 0) (K 1)) (ih _)))

lemma envelope_diagonal (b : Bool) (x : Point v)
    (k : ℕ) (s : QuartetState v) (i : Resolution) :
    envelope N b x x k s i = value (realize N x) b k s i := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have e (a : Label → Slot) : advance (realize N x) s a = advance N s a := rfl
    simp only [envelope,value,ih,e]

theorem table_enclosure {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (l z u : Point v)
    (hl : l ∈ unitCube v) (hu : u ∈ unitCube v) (lo : l ≤ z) (hi : z ≤ u) :
    0 ≤ imageBound shape common rows l u ∧
    imageBound shape common rows l u ≤ coupled shape common rows z ∧
    coupled shape common rows z ≤ imageBound shape common rows u l := by
  have hz : z ∈ unitCube v := ⟨hl.1.trans lo,hi.trans hu.2⟩
  have down (k : Fin q) (i : Resolution) :=
    envelope_monotone shape common hl hu hz lo hi (4*v) (rows k) i
  have up (k : Fin q) (i : Resolution) :=
    envelope_monotone shape common hz hz hl hi lo (4*v) (rows k) i
  refine ⟨fun k i => (down k i).1,fun k i => ?_,fun k i => ?_⟩
  · have h := (down k i).2
    rw [envelope_diagonal] at h
    exact h
  · have h := (up k i).2
    rw [envelope_diagonal] at h
    exact h

lemma score_mono {p b : CFTable q} (hp : 0 ≤ p) (le : p ≤ b) (c : Counts q) :
    score c p ≤ score c b := by
  apply Finset.prod_le_prod₀
  · exact fun k _ => Finset.prod_nonneg fun i _ => pow_nonneg (hp k i) _
  · exact fun k _ => Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hp k i) _)
      (fun i _ => pow_le_pow_left₀ (hp k i) (le k i) _)

theorem score_enclosure {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (c : Counts q) (l z u : Point v)
    (hl : l ∈ unitCube v) (hu : u ∈ unitCube v) (lo : l ≤ z) (hi : z ≤ u) :
    scoreBound shape common rows c l u ≤ score c (coupled shape common rows z) ∧
    score c (coupled shape common rows z) ≤ scoreBound shape common rows c u l := by
  obtain ⟨pos,h,k⟩ := table_enclosure shape common rows l z u hl hu lo hi
  exact ⟨score_mono pos h c,score_mono (pos.trans h) k c⟩

end CoupledQuartets
