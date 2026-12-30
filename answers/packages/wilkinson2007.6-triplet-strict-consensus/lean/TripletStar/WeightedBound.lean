module

public import TripletStar.Display
public import TripletStar.WeightedCertificate

public section
namespace TripletStar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem total_hits (i : Fin 10) (t : Tree) :
    ((selectedWeights i).map fun qw => qw.2 * hits t qw.1).sum = total i t := by
  induction t with
  | empty => simp [hits, total, List.map_const', List.sum_replicate_nat]
  | leaf => simp [hits, total, List.map_const', List.sum_replicate_nat]
  | fork l r il ir =>
    simp only [hits, Nat.mul_add, sum_map_add, il, ir, total, cut]

theorem total_exact (i : Fin 10) (t : Tree) (ht : Valid t) :
    profileScore (selection i) t = total i t := by
  rw [← total_hits]
  have e : ((selectedWeights i).map fun qw => qw.2 * hits t qw.1).sum =
      ((selectedWeights i).map fun qw => qw.2 * if Displays t qw.1 then 1 else 0).sum :=
    sum_eq _ _ _ fun qw _ => by rw [event_unique t ht]
  rw [e]
  unfold selectedWeights
  rw [← drop_zero _ (fun q => if Displays t q then 1 else 0)]
  simp only [profileScore, List.map_map]
  rfl

theorem panel_bound (i : Fin 10) (t : Tree) (ht : Valid t) :
    total i t ≤ budget i (leaves t) := by
  induction t with
  | empty | leaf => exact Nat.zero_le _
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (il hl) (ir hr)) _)
      (panel_splits i _ _ hd)

theorem panel_value_bound (i : Fin 10) (u : Candidate) (hu : u.full) :
    u.value (selection i) ≤ budget i 63 := by
  have h := full_upper (selection i) u hu
  rw [total_exact _ _ hu.1] at h
  have b := panel_bound i u.tree hu.1
  rw [hu.2] at b
  exact Nat.le_trans h b

private theorem near_has_clades (i : Fin 10) (hi : i ∈ blocks)
    (t : Tree) (ht : Valid t) (hp : centerPart (leaves t))
    (hn : budget i (leaves t) ≤ total i t + tolerance i) :
    ∀ F ∈ internal, subset F (leaves t) = true → HasClade t F := by
  induction t with
  | empty => decide +kernel
  | leaf a =>
    have all : ∀ a : Taxon, ∀ F ∈ internal, subset F (leaves (.leaf a)) = true →
        HasClade (.leaf a) F := by decide +kernel
    exact all a
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    rw [leaves, total] at hn
    have bl := panel_bound i l hl
    have br := panel_bound i r hr
    have bs := panel_splits i _ _ hd
    obtain ⟨gl, gr, step⟩ := panel_split_gap i hi _ _ hd hp (by omega)
    intro F hf hs
    rcases step F hf hs with root | left | right
    · exact Or.inl root
    · exact Or.inr (Or.inl (il hl gl (by omega) F hf left))
    · exact Or.inr (Or.inr (ir hr gr (by omega) F hf right))

theorem center_clades (F : Mask) (hf : Nontrivial F) :
    HasClade center F ↔ F ∈ internal := by
  have h : ∀ F : Mask, Nontrivial F → (HasClade center F ↔ F ∈ internal) := by decide +kernel
  exact h F hf

theorem panel_near (i : Fin 10) (hi : i ∈ blocks) (t : Tree) (ht : Valid t)
    (hfull : leaves t = 63) (hs : budget i 63 ≤ profileScore (selection i) t + tolerance i) :
    SameTopology t center := by
  rw [total_exact _ _ ht] at hs
  have hh := near_has_clades i hi t ht (by rw [hfull]; decide +kernel)
    (by rw [hfull]; exact hs)
  have hc : ∀ F ∈ internal, HasClade t F := by
    intro F hf
    exact hh F hf (by rw [hfull]; exact (show ∀ a : Mask, subset a 63 = true by decide +kernel) F)
  intro F hf
  rw [center_clades _ hf]
  refine ⟨?_, hc F⟩
  intro htF
  have maximal : ∀ A : Mask, Nontrivial A → (∀ B ∈ internal, Laminar A B) →
      A ∈ internal := by decide +kernel
  exact maximal _ hf fun B hb => clades_laminar t ht _ _ htF (hc B hb)

/-- Deleting a center cluster costs at least four votes. -/
theorem center_losses :
    (blocks.map fun i => internal.map fun F =>
      retainedProfileScore (selection i) center (fun A => decide (A ≠ F))) =
    [[25, 28, 28, 22], [29, 36, 36, 26], [33, 39, 40, 28]] := by decide +kernel

private theorem center_omission (i : Fin 10) (hi : i ∈ blocks) (F : Mask) (hf : F ∈ internal) :
    retainedProfileScore (selection i) center (fun A => decide (A ≠ F)) + tolerance i < budget i 63 := by
  have all : ∀ j ∈ blocks, ∀ G ∈ internal,
      retainedProfileScore (selection j) center (fun A => decide (A ≠ G)) + tolerance j <
        budget j 63 := by decide +kernel
  exact all i hi F hf

theorem panel_forced (i : Fin 10) (hi : i ∈ blocks) (u : Candidate) (hu : u.full)
    (hs : budget i 63 ≤ u.value (selection i) + tolerance i) :
    sameClusters u (binary center) := by
  have ht := panel_near i hi u.tree hu.1 hu.2
    (Nat.le_trans hs (Nat.add_le_add_right (full_upper (selection i) u hu) _))
  intro F hF
  constructor
  · exact fun h => ⟨(ht F hF).mp h.1, rfl⟩
  intro h
  have hc : HasClade center F := h.1
  refine ⟨(ht F hF).mpr hc, ?_⟩
  cases hkeep : u.keep F with
  | true => rfl
  | false =>
    have small : u.value (selection i) ≤
        retainedProfileScore (selection i) center (fun A => decide (A ≠ F)) := by
      unfold Candidate.value retainedProfileScore
      apply list_sum_le
      intro q hq
      by_cases hq' : RetainedDisplays u.tree u.keep q
      · have other : RetainedDisplays center (fun A => decide (A ≠ F)) q := by
          obtain ⟨A, ha, hk, hs⟩ := (retained_congr _ _ _ ht q hq).mp hq'
          have ne : A ≠ F := fun he => by subst A; simp [hkeep] at hk
          exact ⟨A, ha, decide_eq_true ne, hs⟩
        rw [ite_eq_left hq', ite_eq_left other]
        exact Nat.le_refl _
      · simp [hq']
    have low := center_omission i hi F ((center_clades _ hF).mp hc)
    omega

theorem panel_gap (u : Candidate) (hu : u.full) (hn : ¬ sameClusters u (binary center)) :
    u.value panel ≤ 30 := by
  apply Nat.le_of_not_lt
  intro h
  apply hn
  apply panel_forced 7 (by decide) u hu
  rw [panel_budgets.2.2.2.2.2.2]
  change 32 ≤ u.value panel + 1
  omega

end TripletStar
