import RarefactionSpectrum.Sampling

namespace RarefactionSpectrum
open Finset

private theorem sampleMean_list {α β : Type*} (U : Finset α) (m : ℕ)
    (xs : List β) (f : β → Finset α → ℝ) :
    sampleMean U m (fun S => (xs.map (fun x => f x S)).sum) =
      (xs.map (fun x => sampleMean U m (f x))).sum := by
  induction xs with
  | nil => simp [sampleMean]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : sampleMean U m (fun S => f x S + (xs.map (fun y => f y S)).sum) =
        sampleMean U m (f x) +
          sampleMean U m (fun S => (xs.map (fun y => f y S)).sum) := by
      simp only [sampleMean, sum_add_distrib, add_div]
    rw [ha, ih]

namespace Shape

theorem cutList_subset (t : Shape) (offset : ℕ) :
    ∀ A ∈ cutList t offset, A ⊆ Ico offset (offset+leaves t) := by
  induction t generalizing offset with
  | leaf => simp [cutList]
  | fork l r ihl ihr =>
    intro A hA
    simp only [cutList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with ((rfl | rfl) | hA) | hA
    · intro x hx
      simp only [mem_Ico, leaves] at hx ⊢
      omega
    · intro x hx
      simp only [mem_Ico, leaves] at hx ⊢
      omega
    · intro x hx
      have hh := ihl offset A hA hx
      simp only [mem_Ico, leaves] at hh ⊢
      omega
    · intro x hx
      have hh := ihr (offset+leaves l) A hA hx
      simp only [mem_Ico, leaves] at hh ⊢
      omega

/-- The recursively generated descendant cuts have exactly the declared branch sizes. -/
theorem cutList_sizes (t : Shape) (offset : ℕ) :
    ((cutList t offset).map Finset.card : Multiset ℕ) = sizes t := by
  induction t generalizing offset with
  | leaf => rfl
  | fork l r ihl ihr =>
    simp only [cutList, List.map_append, List.map_cons, List.map_nil, Nat.card_Ico]
    have h₁ : offset+leaves l-offset = leaves l := by omega
    have h₂ : offset+leaves l+leaves r-(offset+leaves l) = leaves r := by omega
    rw [h₁, h₂]
    change ({leaves l, leaves r} : Multiset ℕ) +
        ((cutList l offset).map Finset.card : Multiset ℕ) +
        ((cutList r (offset+leaves l)).map Finset.card : Multiset ℕ) = sizes (fork l r)
    rw [ihl, ihr]
    rfl

theorem rootedMean_is_sampleMean (t : Shape) (m : ℕ) (hm : m ≤ leaves t) :
    sampleMean (range (leaves t)) m (rootedListPD (cutList t 0)) = rootedMean t m := by
  unfold rootedListPD
  rw [sampleMean_list]
  have he :
      ((cutList t 0).map (fun A => sampleMean (range (leaves t)) m (hit A))).sum =
      ((cutList t 0).map (fun A => rootedKernel (leaves t) A.card m)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro A hA
    have hsub : A ⊆ range (leaves t) := by
      simpa only [zero_add, Nat.Ico_zero_eq_range] using cutList_subset t 0 A hA
    have hpd : rootedPD ({()} : Finset Unit) (fun _ => A) (fun _ => (1 : ℝ)) = hit A := by
      funext S
      simp [rootedPD]
    have h := expected_rooted (range (leaves t)) ({()} : Finset Unit) (fun _ => A)
      (fun _ => (1 : ℝ)) (fun _ _ => hsub) m (by simpa using hm)
    rw [hpd] at h
    simpa only [sum_singleton, one_mul, card_range] using h
  rw [he]
  have hc := congrArg
    (fun z : Multiset ℕ => (z.map (fun a => rootedKernel (leaves t) a m)).sum)
    (cutList_sizes t 0)
  simpa only [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def,
    rootedMean] using hc

theorem unrootedMean_is_sampleMean (t : Shape) (m : ℕ) (hm0 : 0 < m)
    (hm : m ≤ leaves t) :
    sampleMean (range (leaves t)) m
      (unrootedListPD (range (leaves t)) (cutList t 0)) = unrootedMean t m := by
  unfold unrootedListPD
  rw [sampleMean_list]
  have he :
      ((cutList t 0).map (fun A => sampleMean (range (leaves t)) m
        (fun S => hit A S * hit (range (leaves t) \ A) S))).sum =
      ((cutList t 0).map (fun A => unrootedKernel (leaves t) A.card m)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro A hA
    have hsub : A ⊆ range (leaves t) := by
      simpa only [zero_add, Nat.Ico_zero_eq_range] using cutList_subset t 0 A hA
    have hpd : unrootedPD (range (leaves t)) ({()} : Finset Unit) (fun _ => A)
        (fun _ => (1 : ℝ)) = fun S => hit A S * hit (range (leaves t) \ A) S := by
      funext S
      simp [unrootedPD]
    have h := expected_unrooted (range (leaves t)) ({()} : Finset Unit) (fun _ => A)
      (fun _ => (1 : ℝ)) (fun _ _ => hsub) m hm0 (by simpa using hm)
    rw [hpd] at h
    simpa only [sum_singleton, one_mul, card_range] using h
  rw [he]
  have hc := congrArg
    (fun z : Multiset ℕ => (z.map (fun a => unrootedKernel (leaves t) a m)).sum)
    (cutList_sizes t 0)
  simpa only [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def,
    unrootedMean] using hc

end Shape
end RarefactionSpectrum
