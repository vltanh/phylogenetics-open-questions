module

public import RootBlob.QuartetAverage

@[expose] public section

noncomputable section

namespace RootBlob

open scoped BigOperators

variable {α Ω : Type*} [Fintype α] [Fintype Ω]

/-- Expected quartet kernel of a finite distribution on genealogies. -/
def mixtureKernel (p : Ω → ℝ) (K : Ω → α → α → α → α → ℝ)
    (a b c d : α) : ℝ := ∑ ω, p ω * K ω a b c d

theorem mixture_laws (p : Ω → ℝ) (K : Ω → α → α → α → α → ℝ)
    (hp : ∑ ω, p ω = 1) (hK : ∀ ω, QuartetLaws (K ω)) :
    QuartetLaws (mixtureKernel p K) where
  pair_left a b c d := by
    unfold mixtureKernel
    apply Finset.sum_congr rfl
    intro ω _
    rw [(hK ω).pair_left]
  pair_right a b c d := by
    unfold mixtureKernel
    apply Finset.sum_congr rfl
    intro ω _
    rw [(hK ω).pair_right]
  pair_swap a b c d := by
    unfold mixtureKernel
    apply Finset.sum_congr rfl
    intro ω _
    rw [(hK ω).pair_swap]
  resolution a b c d := by
    unfold mixtureKernel
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ ω, p ω := by
        apply Finset.sum_congr rfl
        intro ω _
        calc
          _ = p ω * (K ω a b c d + K ω a c b d + K ω a d b c) := by ring
          _ = _ := by rw [(hK ω).resolution, mul_one]
      _ = 1 := hp

theorem mixture_psd (p : Ω → ℝ) (K : Ω → α → α → α → α → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hK : ∀ ω, KernelPSD (K ω)) :
    KernelPSD (mixtureKernel p K) := by
  intro a b w
  have hid : (∑ c, ∑ d, w c * w d * mixtureKernel p K a b c d) =
      ∑ ω, p ω * ∑ c, ∑ d, w c * w d * K ω a b c d := by
    unfold mixtureKernel
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑ c, ∑ ω, ∑ d, w c * w d * (p ω * K ω a b c d) := by
        apply Finset.sum_congr rfl
        intro c _
        exact Finset.sum_comm
      _ = ∑ ω, ∑ c, ∑ d, w c * w d * (p ω * K ω a b c d) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ω _
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro d _
        ring
  rw [hid]
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (hp ω) (hK ω a b w)

/-- Relabelling a genealogy preserves its quartet laws. -/
theorem quartet_laws_pullback {β : Type*} (K : β → β → β → β → ℝ)
    (hK : QuartetLaws K) (f : α → β) :
    QuartetLaws (fun a b c d => K (f a) (f b) (f c) (f d)) where
  pair_left a b c d := hK.pair_left _ _ _ _
  pair_right a b c d := hK.pair_right _ _ _ _
  pair_swap a b c d := hK.pair_swap _ _ _ _
  resolution a b c d := hK.resolution _ _ _ _

/-- Relabelling by a bijection preserves positivity of all quartet slices. -/
theorem kernel_psd_equiv {β : Type*} [Fintype β]
    (K : β → β → β → β → ℝ) (hK : KernelPSD K) (e : α ≃ β) :
    KernelPSD (fun a b c d => K (e a) (e b) (e c) (e d)) := by
  intro a b w
  have h := hK (e a) (e b) (fun c => w (e.symm c))
  have heq : (∑ c, ∑ d, w c * w d * K (e a) (e b) (e c) (e d)) =
      ∑ c, ∑ d, w (e.symm c) * w (e.symm d) * K (e a) (e b) c d := by
    apply Fintype.sum_equiv e
    intro c
    apply Fintype.sum_equiv e
    intro d
    simp
  rwa [← heq] at h

end RootBlob
