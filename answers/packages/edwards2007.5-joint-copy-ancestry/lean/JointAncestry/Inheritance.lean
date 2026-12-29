module

public import JointAncestry.ComparisonDefs
public import JointAncestry.Panel

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

attribute [local instance 2500] Classical.propDecidable

theorem shared_schedule {I C : Type*} [Fintype I] [Fintype C] (k : C)
    (t : List (Law (I → I))) (x y : I) (ρ : ℝ) (d : ℕ) (h : shared ρ t x y d) :
    schedule ρ (t.map (fun p => push p vertical)) (x,k) (y,k) d := by
  induction t generalizing x y d with
  | nil =>
    change x ≠ y at h
    simp [schedule,h]
  | cons p t ih =>
    obtain ⟨hx,hw,ht⟩ := h
    rw [List.map_cons,schedule]
    refine ⟨by simp [hx],?_,?_⟩
    · rw [avg_push]
      simpa [hit,vertical] using hw
    intro u hu a b ha hb hn
    have ex : ∃ v, 0 < p.prob v ∧ vertical v = u := by
      by_contra! he
      have : (push p vertical).prob u ≤ 0 := by
        change avg p (fun v => if vertical v = u then 1 else 0) ≤ 0
        apply le_trans _ (avg_const p 0).le
        exact avg_mono p fun v hv => by simp [he v hv]
      exact (not_lt.mpr this) hu
    obtain ⟨v,hv,rfl⟩ := ex
    simp only [vertical,Option.some.injEq] at ha hb
    subst a b
    apply ih
    apply ht v hv
    simpa using hn


end JointAncestry
end
