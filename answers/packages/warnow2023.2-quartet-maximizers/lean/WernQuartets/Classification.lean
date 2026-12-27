module
public import WernQuartets.Optima
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

/-- Theorem 2, local choices parameterize maximum-support trees without duplicates. -/
theorem local_maximizers {ell : ℕ} (h : 6 ≤ ell) :
    Function.Injective (placementProfile (ell := ell)) ∧
      Set.range (placementProfile (ell := ell)) = fits ell (cycleSupport ell) ∧
      Set.ncard (fits ell (cycleSupport ell)) = Nat.choose (ell-1) 2 - 1 := by
  have hInj := placement_inj h
  have eq : Set.range (placementProfile (ell := ell)) = fits ell (cycleSupport ell) := by
    refine Set.Subset.antisymm ?_ (fun Q r => placement_complete h Q (coherent_binary r.1) r.2)
    rintro _ ⟨p,rfl⟩
    exact placement_fits h p
  exact ⟨hInj,eq,by rw [← eq,Set.ncard_range_of_injective hInj,placement_count ell h]⟩

/-- Theorem 3, the maximum-score trees are exactly the independent local resolutions. -/
theorem global_maximizers {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    Function.Injective (planProfile S) ∧
      Set.range (planProfile S) = maximizers n (networkSupport S) ∧
      (∀ T ∈ maximizers n (networkSupport S), quartetSupport (networkSupport S) T =
        Nat.choose n 4) ∧
      Set.ncard (maximizers n (networkSupport S)) =
        ∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) := by
  have inj : Function.Injective (planProfile S) := by
    intro p q eq
    have raw := spliced_inj S (a₁ := fun i => placementProfile (p i))
      (a₂ := fun i => placementProfile (q i)) eq
    exact funext fun i => placement_inj (S.large i) (congrFun raw i)
  obtain ⟨opt,best⟩ := attained _ (support_symmetry S)
    ⟨_,plan_fits hn S (fun i => extreme (S.large i))⟩
  have eq : Set.range (planProfile S) = maximizers n (networkSupport S) := by
    rw [opt]
    apply Set.Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      exact plan_fits hn S p
    · rintro Q ⟨q,sub⟩
      have co := coherent_binary q
      have port (i : Fin S.count) := placement_complete (S.large i) (restrictPorts S Q i)
        (restrict_coherent S co i) (restrict_sub sub i)
      choose p hp using port
      exact ⟨p,(congrArg (spliced S) (funext hp)).trans (determined co sub).symm⟩
  exact ⟨inj,eq,best,by rw [← eq,Set.ncard_range_of_injective inj,plan_count]⟩

/-- Theorem 4, the central cherry is optimal and cannot be obtained by any cycle-edge deletion. -/
theorem six_cycle_obstruction :
    ∃ p : Placement 6, p.leftGap = 2 ∧ p.rightGap = 2 ∧ p.cherry = true ∧
      placementProfile p ∈ maximizers 6 (cycleSupport 6) ∧
      ∀ cut : Fin 6, placementProfile p ≠ edgeDeletedCycleProfile cut := by
  let p : Placement 6 := ⟨2,2,true,by decide,by decide,by decide,fun _ => rfl⟩
  have hp := placement_fits (by decide : 6 ≤ 6) p
  exact ⟨p,rfl,rfl,rfl,(attained _ (cycle_symmetry 6) ⟨_,hp⟩).1.symm ▸ hp,
    interior_cherry_obstruction p rfl (by decide) (by decide)⟩

/-- Theorem 4, uniform ties on completed six-cycle support select the genetic tree with chance one ninth. -/
theorem six_cycle_uniform :
    uniformSuccess (cycleSupport 6) (caterpillar geneticRank) = (1 : ℚ) / 9 := by
  have h := placement_fits (by decide : 6 ≤ 6) (extreme (by decide))
  rw [extreme_profile] at h
  unfold uniformSuccess
  rw [(attained _ (cycle_symmetry 6) ⟨_,h⟩).1,ite_eq_left h,
    (local_maximizers (by decide : 6 ≤ 6)).2.2]
  norm_num [Nat.choose]

theorem genetic_uniform {n s : ℕ} (hn : 4 ≤ n) (S : Scaffold n s) :
    uniformSuccess (networkSupport S) (geneticProfile S) =
    1 / ((∏ c : Fin S.count, (Nat.choose (S.size c-1) 2 - 1) : ℕ) : ℚ) := by
  obtain ⟨_,eq,_,count⟩ := global_maximizers hn S
  obtain ⟨p,⟨_,ep⟩,_⟩ := select_genetic hn S
  have mem : geneticProfile S ∈ maximizers _ (networkSupport S) := eq ▸ Set.mem_range.mpr ⟨p,ep⟩
  unfold uniformSuccess
  rw [ite_eq_left mem,count]

end WernQuartets
