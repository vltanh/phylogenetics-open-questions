module

public import RareLandscape.KernelReset

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

lemma constant_difference {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (T : Tree X V) (M R : V × V → Matrix S S ℝ) (c : ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1)
    (hR : ∀ e ∈ T.arcs, ∀ g, (∑ h, R e g h) = 1)
    (hle : ∀ η, c * stateMass P T R T.arcs η ≤ stateMass P T M T.arcs η) :
    (∑ g, TreeLaw T P.pi M (fun _ => g)) -
      c * (∑ g, TreeLaw T P.pi R (fun _ => g)) ≤ 1 - c := by
  classical
  obtain ⟨x⟩ := tree_leaves T
  let D := fun η => stateMass P T M T.arcs η - c * stateMass P T R T.arcs η
  have ht : (∑ η, D η) = 1 - c := by
    unfold D
    rw [sum_sub_distrib,← mul_sum,state_total P T M hM,state_total P T R hR,mul_one]
  rw [← ht,mul_sum,← sum_sub_distrib]
  have hsum (g) : TreeLaw T P.pi M (fun _ => g) - c * TreeLaw T P.pi R (fun _ => g) =
      ∑ η, if LeafMatch T (fun _ => g) η then D η else 0 := by
    rw [tree_assignment_sum P,tree_assignment_sum P,mul_sum,← sum_sub_distrib,sum_filter]
  simp_rw [hsum]
  rw [sum_comm]
  refine sum_le_sum fun η _ => ?_
  have hd : 0 ≤ D η := sub_nonneg.mpr (hle η)
  calc
    _ ≤ ∑ g, if η (T.leaf x) = g then D η else 0 := by
      refine sum_le_sum fun g _ => ?_
      split
      · rename_i h
        simp [h x]
      split <;> simp [hd]
    _ = _ := by simp

/-- `lem:reset` A minorization by the stationary kernel forces a positive nonconstant mass. -/
theorem tree_const_gap {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1)
    (hn : ∀ e ∈ T.arcs, ∀ g h, 0 ≤ M e g h)
    (hs : ∀ e ∈ T.arcs, ∀ h, (∑ g, P.pi g * M e g h) = P.pi h)
    (e : V × V) (he : e ∈ T.arcs) (c : ℝ) (hc : 0 < c)
    (hreset : ∀ g h, c * P.pi h ≤ M e g h) :
    (∑ g, TreeLaw T P.pi M (fun _ => g)) ≤ 1 - c * (1 - ∑ g, P.pi g ^ 2) := by
  let R := fun b => if b = e then Matrix.of (fun _ h => P.pi h) else M b
  have hr (g h) : R e g h = P.pi h := by simp [R]
  have hR (b) (hb : b ∈ T.arcs) (g) : (∑ h, R b g h) = 1 := by
    by_cases h : b = e
    · subst b; simp [hr,P.total]
    simp [R,h,hM b hb]
  have hrn (b) (hb : b ∈ T.arcs) (g h) : 0 ≤ R b g h := by
    by_cases hu : b = e
    · subst b; rw [hr]; exact (P.positive h).le
    simpa [R,hu] using hn b hb g h
  have hrs (b) (hb : b ∈ T.arcs) (h) : (∑ g, P.pi g * R b g h) = P.pi h := by
    by_cases hu : b = e
    · subst b; simp [hr,← sum_mul,P.total]
    simpa [R,hu] using hs b hb h
  have hle (η : V → S) :
      c * stateMass P T R T.arcs η ≤ stateMass P T M T.arcs η := by
    have eq : (∏ b ∈ T.arcs.erase e, R b (η b.1) (η b.2)) =
        ∏ b ∈ T.arcs.erase e, M b (η b.1) (η b.2) := by
      exact prod_congr rfl fun b hb => by simp [R,(mem_erase.mp hb).1]
    rw [full_mass,full_mass,← mul_prod_erase T.arcs (fun b => R b (η b.1) (η b.2)) he,
      ← mul_prod_erase T.arcs (fun b => M b (η b.1) (η b.2)) he,eq,hr,mul_left_comm c,← mul_assoc c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hreset _ _)
      (prod_nonneg fun b hb => hn b (mem_erase.mp hb).2 _ _)) (P.positive _).le
  have h1 := constant_difference P T M R c hM hR hle
  have h2 := tree_reset P T R hR hrn hrs e he hr
  linarith [mul_le_mul_of_nonneg_left h2 hc.le]

end RareLandscapeProof
