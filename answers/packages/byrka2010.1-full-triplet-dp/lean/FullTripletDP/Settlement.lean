module

public import FullTripletDP.Comparison
public import FullTripletDP.Exchange

@[expose] public section

namespace FullTripletDP

private theorem within_append (x y : Arm) : within (x ++ y) = within x + within y := by
  simp [within]

private theorem arm_count (x : Arm) : choose2 (mass x) = within x + pairs x := by
  simpa only [mass, within, pairs, List.map_map, Function.comp_def] using
    pairs_partition (x.map Prod.fst)

theorem reserve_identity (f : Frame) :
    f.value + f.w.1 * within f.arms + f.reserve =
      gains f.arms + f.w.2 + rim f.useD (mass f.x) (mass f.y) (mass f.z) f.w.1 := by
  obtain ⟨m, x, y, z, w⟩ := f
  cases m <;>
    simp [Frame.value, Frame.reserve, Frame.arms, rim, mixed, gains_append, within_append,
      link, dLink, choose2_add, arm_count] <;> ring

theorem arm_bound (x : Arm) (d : ℕ)
    (h : ∀ u ∈ x, 0 < u.1 ∧ u.1 ≤ d ∧ u.2 ≤ best u.1) :
    gains x ≤ d * within x ∧ (gains x = d * within x → x = leaves (mass x)) := by
  induction x with
  | nil => exact ⟨by simp [gains, within], fun _ => rfl⟩
  | cons u x ih =>
      obtain ⟨hp, hs, hv⟩ := h u (by simp)
      obtain ⟨h₁, e₁⟩ := child_saving d u hp hs hv
      obtain ⟨h₂, e₂⟩ := ih (fun v hv => h v (by simp [hv]))
      change u.2 + gains x ≤ d * (choose2 u.1 + within x) ∧
        (u.2 + gains x = d * (choose2 u.1 + within x) → _)
      rw [Nat.mul_add]
      refine ⟨Nat.add_le_add h₁ h₂, fun he => ?_⟩
      have hu := e₁ (by omega)
      have hx := e₂ (by omega)
      rw [hu, show mass ((1, 0) :: x) = mass x + 1 by simp [mass, Nat.add_comm]]
      exact congrArg (fun p => (1, 0) :: p) hx

theorem settled_bound (f : Frame) (hs : settled f) (hb : bounded f.size f.bag) :
    f.value ≤ best f.size ∧
    (best f.size ≤ f.value → f.arms = leaves (mass f.arms) ∧ f.w.2 = best f.w.1) := by
  obtain ⟨hp, ht, hw⟩ := hb f.w (by simp [Frame.bag])
  have ha : ∀ u ∈ f.arms, 0 < u.1 ∧ u.1 ≤ f.w.1 ∧ u.2 ≤ best u.1 := by
    intro u hu
    have hm : u ∈ f.bag := List.mem_append_left _ hu
    exact ⟨(hb u hm).1, hs u hm, (hb u hm).2.2⟩
  obtain ⟨hcost, he⟩ := arm_bound _ _ ha
  have hf : rim f.useD (mass f.x) (mass f.y) (mass f.z) f.w.1 + best f.w.1 ≤ best f.size :=
    frame_upper _ _ _ _ _ (by unfold Frame.size at ht; omega) hp
  have := reserve_identity f
  exact ⟨by omega, fun h => ⟨he (by omega), by omega⟩⟩

theorem block_bound (g : Block) (hb : bounded g.size g.children) :
    g.excess ≤ best g.size ∧
    (best g.size ≤ g.excess → g.margin = 0 ∧
      ∃ s d, 0 < s ∧ 0 < d ∧ s + d = g.size ∧
        g.children.Perm (leaves s ++ [(d, best d)])) := by
  obtain ⟨f, hs, hp, hn, hv⟩ := settle g.fold
  have ht : f.size = g.size := hn.symm.trans (fold_size g)
  have hperm := (fold_perm g).trans hp
  have hf : bounded f.size f.bag := by
    rw [ht]
    exact fun v h => hb v (hperm.mem_iff.mpr h)
  obtain ⟨hub, heq⟩ := settled_bound f hs hf
  rw [fold_gain] at hv
  rw [ht] at hub heq
  refine ⟨by omega, fun h => ⟨by omega, ?_⟩⟩
  obtain ⟨harms, hw⟩ := heq (by omega)
  have ht' : mass f.arms + f.w.1 = g.size := by
    rw [← ht, Frame.arms, mass_append, mass_append]
    rfl
  obtain ⟨hpos, hlt, _⟩ := hf f.w (by simp [Frame.bag])
  rw [ht] at hlt
  refine ⟨mass f.arms, f.w.1, by omega, hpos, ht', ?_⟩
  change g.children.Perm (f.arms ++ [f.w]) at hperm
  have hh : f.w = (f.w.1, best f.w.1) := Prod.ext rfl hw
  rw [harms, hh] at hperm
  exact hperm

theorem level_upper (n t : ℕ) (h : LevelTwo n t) : t ≤ best n := by
  induction h with
  | leaf => exact Nat.zero_le _
  | graft g ok _ ih =>
      exact (block_bound g (fun u hu => ⟨(ok.2 u hu).1, (ok.2 u hu).2, ih u hu⟩)).1

end FullTripletDP
