module
public import FastMulRFSCritical.Basic

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical

variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma exchange (μ : Law X) (ν : Law Y) (f : X → Y → ℝ) :
    avg μ (fun x => avg ν (f x)) = avg ν (fun y => avg μ (fun x => f x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _)

private lemma expand (μ : Law X) (ν : Law Y) (f g : X → Y → ℝ) :
    avg μ (fun x => avg ν (fun y => f x y + g x y)) =
      avg μ (fun x => avg ν (f x)) + avg μ (fun x => avg ν (g x)) := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

private lemma uniformAnchor (μ : Law X) (ν : Law Y) (q : Y → ℝ)
    (L : X → Y → ℝ) (hq : ∀ y, 0 ≤ q y) :
    ∃ i, avg μ (fun x => avg ν (fun y => L x y * q y)) ≤
      avg μ (fun x => avg ν (fun y => L x i * q y)) := by
  have hn : (Finset.univ : Finset Y).Nonempty := by
    obtain ⟨i,hi,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ν.total.trans_ne one_ne_zero)
    exact ⟨i,hi⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun y => avg μ (fun x => L x y)) hn
  refine ⟨i, ?_⟩
  rw [exchange,exchange μ]
  apply LL.avg_mono
  intro y
  rw [LL.avg_scale, LL.avg_scale]
  exact mul_le_mul_of_nonneg_right (hi y (Finset.mem_univ y)) (hq y)

/-- For independent daughter observations, rooted restrictions can be
anchored once for the entire distribution. The common term includes
the cases in which one daughter has no surviving observations. -/
theorem rootDominance {X Y : Type} [Fintype X] [Fintype Y]
    (μ : Law X) (ν : Law Y) (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (common left right extra base : X → Y → ℝ)
    (joined : Y → X → X → Y → ℝ)
    (old : ∀ x y, base x y ≤ common x y + left x y * q y + right x y * p x)
    (new : ∀ i j x y, common x y + left x i * q y + right j y * p x +
      extra x y ≤ joined i j x y) :
    ∃ i j, avg μ (fun x => avg ν (base x)) + avg μ (fun x => avg ν (extra x)) ≤
      avg μ (fun x => avg ν (joined i j x)) := by
  obtain ⟨i,hi⟩ := uniformAnchor μ ν q left hq
  obtain ⟨j,hj⟩ := uniformAnchor ν μ p (fun y x => right x y) hp
  rw [exchange, exchange ν] at hj
  refine ⟨i,j,?_⟩
  have ho := LL.avg_mono μ (fun x => LL.avg_mono ν (old x))
  have hn := LL.avg_mono μ (fun x => LL.avg_mono ν (new i j x))
  rw [expand, expand μ] at ho
  rw [expand, expand μ, expand μ] at hn
  linarith

end FastMulRFSCritical
