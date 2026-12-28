module
public import SparseSplits.Witness
public import SparseSplits.Robust
public import SparseSplits.Local
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory
open scoped SparseSplits

theorem coverage {n m g b : ℕ} {ι : Type} [Fintype ι]
    (π : Groups n m ι) (truth : Candidate n) (valid : truth.valid g)
    (X Z : Alignment n m) (clean : truth.clean X)
    (near : (changed π X Z).card ≤ b) :
    truth ∈ feasible g π Z b ∧ (best g π Z b).Nonempty ∧
      ∀ N ∈ best g π Z b, N.1.val ≤ truth.1.val := by
  have admit := Candidate.clean_admits clean valid near
  have spec := bestSpec π Z ⟨truth,admit⟩
  exact ⟨admit,spec.1,fun N hN => (spec.2 N hN).2 _ admit⟩

theorem robustRecovery {Ω : Type*} [MeasurableSpace Ω] {n m g b : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin m → Ω → Call n)
    (meas : ∀ j, Measurable (X j)) (indep : iIndepFun X μ)
    (property : Candidate n → Prop) (γ : ℝ) (taxa : 2 ≤ n) (hm : 0 < m)
    (separation : ∀ N : Candidate n, N.valid g → ¬property N → ∀ j,
      γ ≤ μ.real {ω | ¬∃ s, N.2.displays s ∧ agrees (X j ω) s})
    (room : 2 * (b:ℝ) < (m:ℝ)*γ) :
    μ.real {ω | ∃ Z, (changed (columnGroups n m) (fun j => X j ω) Z).card ≤ b ∧
        ¬forced g (columnGroups n m) Z b property} ≤
      (((networks n g).filter fun N => ¬property N).card:ℝ) *
        Real.exp (-2 * ((m:ℝ)*γ - 2*b)^2 / m) := by
  let R := (networks n g).filter fun N => ¬property N
  refine (measureReal_mono ?_).trans (witnessTail μ X meas indep R γ hm
    (fun N h => separation N (mem_networks.mp (mem_filter.mp h).1) (mem_filter.mp h).2) room)
  rintro ω ⟨Z,near,fail⟩
  have bad : ¬forced g (columnGroups n m) (fun j => X j ω) (b+b) property :=
    fun good => fail ((radiusSpec _ _ b b property).mp good Z near)
  unfold forced at bad
  push Not at bad
  obtain ⟨N,adm,wrong⟩ := bad
  obtain ⟨hv,hf⟩ := mem_feasible.mp adm
  exact ⟨N,mem_filter.mpr ⟨mem_networks.mpr hv,wrong⟩,
    by rw [two_mul]; exact (column_spec taxa N hv _ _).mp hf⟩

end SparseSplits
