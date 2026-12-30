module

public import Discordance.Pencil
public import Discordance.Clock

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {S T I : Type*} [Fintype S] [Fintype T] [Fintype I]

/-- `thm:rates` A finite panel detects every distinction between competing rate models. -/
theorem clock_cutoff (A : S → S → ℝ) (B : T → T → ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hb : ∀ i j, 0 ≤ B i j)
    (p f : S → ℝ) (q g : T → ℝ) (hp : probLaw p) (hq : probLaw q)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hcard : Fintype.card S + Fintype.card T ≤ Fintype.card I + 1) :
    (∀ i, clockCurve A p f (s i) = clockCurve B q g (s i)) ↔
    ∀ t, 0 < t → clockCurve A p f t = clockCurve B q g t := by
  refine ⟨fun h t ht => ?_, fun h i => h (s i) (hs i)⟩
  let V := (S → ℝ) × (T → ℝ)
  let e : V := (1, 1)
  let v : V := (f, g)
  let Q := (drift A).prodMap (drift B)
  let L : V →ₗ[ℝ] ℝ :=
    (mean p).comp (LinearMap.fst _ _ _) - (mean q).comp (LinearMap.snd _ _ _)
  let x (r : ℝ) : V := (clockValue A r f, clockValue B r g)
  have he : e ≠ 0 := by
    intro he
    have hone : mean p 1 = 1 := by simpa [mean] using hp.2
    have hz : (1 : S → ℝ) = 0 := congrArg Prod.fst he
    rw [hz, map_zero] at hone
    exact zero_ne_one hone
  have hz : Q e = 0 := Prod.ext (drift_constant _) (drift_constant _)
  have hl : L e = 0 := by
    change mean p 1 - mean q 1 = 0
    simp [mean, hp.2, hq.2]
  have hr (r : ℝ) (hr : 0 < r) : Q (x r) = r • x r - r • v :=
    Prod.ext (clock_formula ha hr f) (clock_formula hb hr g)
  have hn : Module.finrank ℝ V ≤ Fintype.card I + 1 := by
    simpa [V, Module.finrank_prod, Module.finrank_pi] using hcard
  have hc : Function.Injective (t • (LinearMap.id : V →ₗ[ℝ] V) - Q) := by
    intro x y heq
    exact Prod.ext (clock_injective ha ht (congrArg Prod.fst heq))
      (clock_injective hb ht (congrArg Prod.snd heq))
  have hg (i) : L (x (s i)) = 0 := sub_eq_zero.mpr (h i)
  exact sub_eq_zero.mp (resolvent_span Q e v he hz s hs hi hn (fun i => x (s i))
    (fun i => hr _ (hs i)) L hl hg t hc (x t) (hr _ ht))

end Discordance.Proof
