module

public import FullTripletDP.Fold

@[expose] public section

namespace FullTripletDP

private theorem le_of_add_nonneg (a b c : ℕ) (eq : a + c = b) : a ≤ b := by omega

private theorem front (u : Bud) (x : Arm) :
    mass (u :: x) = u.1 + mass x ∧ gains (u :: x) = u.2 + gains x ∧
    pairs (u :: x) = u.1 * mass x + pairs x := by
  exact ⟨rfl, rfl, rfl⟩

private theorem exchange_perm (p x r s : Arm) (w u : Bud)
    (hp : x.Perm (u :: r)) :
    (p ++ x ++ s ++ [w]).Perm (p ++ (w :: r) ++ s ++ [u]) := by
  have h₁ : (u :: ((r ++ s) ++ [w])).Perm (u :: w :: (r ++ s)) :=
    List.Perm.cons u (by simpa using (List.perm_middle (l₁ := r ++ s) (l₂ := [])))
  have h₂ : (w :: ((r ++ s) ++ [u])).Perm (w :: u :: (r ++ s)) :=
    List.Perm.cons w (by simpa using (List.perm_middle (l₁ := r ++ s) (l₂ := [])))
  refine ((hp.append_left p).append_right s |>.append_right [w]).trans ?_
  simpa [List.append_assoc] using
    (h₁.trans ((List.Perm.swap w u (r ++ s)).trans h₂.symm)).append_left p


private theorem exchange_x (m : Bool) (x y z : Arm) (w u : Bud)
    (hm : u ∈ x) (hw : w.1 ≤ u.1) :
    ∃ f : Frame, f.w = u ∧ (Frame.mk m x y z w).bag.Perm f.bag ∧
      (Frame.mk m x y z w).value ≤ f.value := by
  let r := x.erase u
  have hp : x.Perm (u :: r) := List.perm_cons_erase hm
  refine ⟨⟨m, w :: r, y, z, u⟩, rfl, ?_, ?_⟩
  · simpa [Frame.bag, List.append_assoc] using exchange_perm ([]) x r (y ++ z) w u hp
  · have hm' : mass x = mass (u :: r) := (hp.map Prod.fst).sum_eq
    have hg' : gains x = gains (u :: r) := (hp.map Prod.snd).sum_eq
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hw
    simp only [Frame.value, hm', hg', pairs_perm _ _ hp, front, hl]
    cases m
    · exact le_of_add_nonneg _ _ (l * (pairs r + pairs y + pairs z + 2 * mass y * mass r + mass z * mass r)) (by simp [mixed]; ring)
    · exact le_of_add_nonneg _ _ (l * (pairs r + pairs y + pairs z + 2 * mass y * mass r)) (by simp [mixed]; ring)


private theorem exchange_y (m : Bool) (x y z : Arm) (w u : Bud)
    (hm : u ∈ y) (hw : w.1 ≤ u.1) :
    ∃ f : Frame, f.w = u ∧ (Frame.mk m x y z w).bag.Perm f.bag ∧
      (Frame.mk m x y z w).value ≤ f.value := by
  let r := y.erase u
  have hp : y.Perm (u :: r) := List.perm_cons_erase hm
  refine ⟨⟨m, x, w :: r, z, u⟩, rfl, ?_, ?_⟩
  · simpa [Frame.bag, List.append_assoc] using exchange_perm (x) y r (z) w u hp
  · have hm' : mass y = mass (u :: r) := (hp.map Prod.fst).sum_eq
    have hg' : gains y = gains (u :: r) := (hp.map Prod.snd).sum_eq
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hw
    simp only [Frame.value, hm', hg', pairs_perm _ _ hp, front, hl]
    cases m
    · exact le_of_add_nonneg _ _ (l * (pairs x + pairs r + pairs z + mass x * mass z + 2 * mass x * mass r + mass z * mass r)) (by simp [mixed]; ring)
    · exact le_of_add_nonneg _ _ (l * (pairs x + pairs r + pairs z + 2 * mass x * mass r)) (by simp [mixed]; ring)


private theorem exchange_z (m : Bool) (x y z : Arm) (w u : Bud)
    (hm : u ∈ z) (hw : w.1 ≤ u.1) :
    ∃ f : Frame, f.w = u ∧ (Frame.mk m x y z w).bag.Perm f.bag ∧
      (Frame.mk m x y z w).value ≤ f.value := by
  let r := z.erase u
  have hp : z.Perm (u :: r) := List.perm_cons_erase hm
  refine ⟨⟨m, x, y, w :: r, u⟩, rfl, ?_, ?_⟩
  · simpa [Frame.bag, List.append_assoc] using exchange_perm (x ++ y) z r ([]) w u hp
  · have hm' : mass z = mass (u :: r) := (hp.map Prod.fst).sum_eq
    have hg' : gains z = gains (u :: r) := (hp.map Prod.snd).sum_eq
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hw
    simp only [Frame.value, hm', hg', pairs_perm _ _ hp, front, hl]
    cases m
    · exact le_of_add_nonneg _ _ (l * (pairs y + pairs r + mass x * mass y + 2 * mass x * mass r + mass y * mass r)) (by simp [mixed]; ring)
    · exact le_of_add_nonneg _ _ (l * (pairs r + mass x * mass y + mass x * mass r + mass y * mass r)) (by simp [mixed]; ring)


theorem exchange (f : Frame) (u : Bud) (hu : u ∈ f.bag) (hw : f.w.1 ≤ u.1) :
    ∃ g : Frame, g.w = u ∧ f.bag.Perm g.bag ∧ f.value ≤ g.value := by
  obtain ⟨m, x, y, z, w⟩ := f
  simp only [Frame.bag, List.mem_append, List.mem_singleton] at hu
  rcases hu with ((hx | hy) | hz) | rfl
  · exact exchange_x m x y z w u hx hw
  · exact exchange_y m x y z w u hy hw
  · exact exchange_z m x y z w u hz hw
  · exact ⟨_, rfl, List.Perm.refl _, le_rfl⟩

theorem bag_size (f : Frame) : mass f.bag = f.size := by
  simp [Frame.bag, Frame.size, mass, Nat.add_assoc]

theorem settle (f : Frame) :
    ∃ g : Frame, settled g ∧ f.bag.Perm g.bag ∧ f.size = g.size ∧ f.value ≤ g.value := by
  have hw : f.w ∈ f.bag := by simp [Frame.bag]
  obtain ⟨u, hu, high⟩ := f.bag.toFinset.exists_max_image Prod.fst
    ⟨f.w, List.mem_toFinset.mpr hw⟩
  obtain ⟨g, hg, hp, hv⟩ := exchange f u (List.mem_toFinset.mp hu)
    (high _ (List.mem_toFinset.mpr hw))
  refine ⟨g, ?_, hp, ?_, hv⟩
  · intro v hv
    rw [hg]
    exact high _ (List.mem_toFinset.mpr (hp.mem_iff.mpr hv))
  · rw [← bag_size, ← bag_size]
    exact (hp.map Prod.fst).sum_eq

end FullTripletDP
