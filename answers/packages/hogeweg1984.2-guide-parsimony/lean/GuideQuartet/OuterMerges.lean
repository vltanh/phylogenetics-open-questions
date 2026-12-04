module
public import GuideQuartet.GuideSchedule

@[expose] public section
namespace GuideQuartet
open Finset
open scoped BigOperators

def groupUnion (s : Finset ℕ) : Finset ℕ := s.biUnion groupBlock

theorem mem_groupUnion {s : Finset ℕ} {i : ℕ} : i ∈ groupUnion s ↔ i/4 ∈ s := by
  simp [groupUnion, mem_groupBlock]

theorem groupUnion_range (r : ℕ) : groupUnion (range r) = range (4*r) := by
  ext i
  rw [mem_groupUnion, mem_range, mem_range]
  omega

private theorem groupBlock_disjoint (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint groupBlock := by
  intro a _ b _ he
  change Disjoint (groupBlock a) (groupBlock b)
  rw [Finset.disjoint_left]
  intro i ha hb
  exact he ((mem_groupBlock.mp ha).symm.trans (mem_groupBlock.mp hb))

theorem card_groupUnion (s : Finset ℕ) : (groupUnion s).card = 4*s.card := by
  rw [groupUnion, card_biUnion (groupBlock_disjoint s)]
  simp [groupBlock_card, mul_comm]

private theorem groupBlock_load (b w : ℚ) (g : ℕ) :
    (∑ i ∈ groupBlock g, groupLoad b w (i%4)) = 14*b + 2*w := by
  have ha : 4*g ∉ ({4*g+1, 4*g+2, 4*g+3} : Finset ℕ) := by simp
  have hb : 4*g+1 ∉ ({4*g+2, 4*g+3} : Finset ℕ) := by simp
  have hc : 4*g+2 ∉ ({4*g+3} : Finset ℕ) := by simp
  rw [groupBlock, sum_insert ha, sum_insert hb, sum_insert hc, sum_singleton]
  norm_num [Nat.mul_add_mod, Nat.mul_mod, groupLoad, siteWeight, localState, Fin.sum_univ_four]
  ring

private theorem groupUnion_load (b w : ℚ) (s : Finset ℕ) :
    (∑ i ∈ groupUnion s, groupLoad b w (i%4)) = s.card * (14*b + 2*w) := by
  rw [groupUnion, sum_biUnion (groupBlock_disjoint s)]
  simp [groupBlock_load, nsmul_eq_mul]
  ring

theorem mean_complete_groups (m : ℕ) (b w : ℚ) (A B : Tree) (a z : Finset ℕ)
    (ha : leaves A = groupUnion a) (hz : leaves B = groupUnion z)
    (ha' : a ⊆ range m) (hz' : z ⊆ range m) (hd : Disjoint a z) :
    meanDist (groupedMatrix m b w) A B = 7*b + w := by
  have hapos : 0 < (leaves A).card := card_pos.mpr (leaves_nonempty A)
  have hzpos : 0 < (leaves B).card := card_pos.mpr (leaves_nonempty B)
  have denom : 0 < ((leaves A).card * (leaves B).card : ℚ) :=
    mul_pos (by exact_mod_cast hapos) (by exact_mod_cast hzpos)
  unfold meanDist
  apply (div_eq_iff (ne_of_gt denom)).2
  rw [ha, hz]
  have hdist : (∑ i ∈ groupUnion a, ∑ j ∈ groupUnion z, groupedMatrix m b w i j) =
      ∑ i ∈ groupUnion a, ∑ j ∈ groupUnion z, (groupLoad b w (i%4) + groupLoad b w (j%4)) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hi' := mem_groupUnion.mp hi
    have hj' := mem_groupUnion.mp hj
    have hI := mem_range.mp (ha' hi')
    have hJ := mem_range.mp (hz' hj')
    have H : i/4 ≠ j/4 := fun he => (disjoint_left.mp hd) hi' (he ▸ hj')
    exact groupedMatrix_other m b w i j (by omega) (by omega) H
  rw [hdist]
  simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, groupUnion_load]
  simp only [card_groupUnion, Nat.cast_mul, Nat.cast_ofNat]
  ring

def outerForest (m r : ℕ) : Finset Tree := insert (wrongGuide r) ((Ico r m).image wrongGroup)

private theorem wrongGroup_injective : Function.Injective wrongGroup := by
  intro a b he
  exact (piece_eq.mp (show piece a 6 = piece b 6 from he)).1

private theorem outer_two_ne (r g : ℕ) (hr : 0 < r) (hg : r ≤ g) :
    wrongGuide r ≠ wrongGroup g := by
  intro h
  have hleaves := congrArg leaves h
  rw [show leaves (wrongGuide r) = range (4*r) from leaves_combineGroups _ leaves_wrongGroup r hr,
    leaves_wrongGroup] at hleaves
  have hm : 0 ∈ groupBlock g := hleaves ▸ mem_range.mpr (by omega : 0 < 4*r)
  have hz := mem_groupBlock.mp hm
  omega

private theorem outer_phase_sets (m r : ℕ) (hr : 0 < r) (hrm : r ≤ m)
    (U V : Tree) (hU : U ∈ outerForest m r) (hV : V ∈ outerForest m r) (hne : U ≠ V) :
    ∃ a z : Finset ℕ, leaves U = groupUnion a ∧ leaves V = groupUnion z ∧
      a ⊆ range m ∧ z ⊆ range m ∧ Disjoint a z := by
  have front_eq : leaves (wrongGuide r) = groupUnion (range r) := by
    rw [groupUnion_range]
    exact leaves_combineGroups _ leaves_wrongGroup r hr
  have group_eq (g : ℕ) : leaves (wrongGroup g) = groupUnion {g} := by
    simp [groupUnion, leaves_wrongGroup]
  have front_sub : range r ⊆ range m := range_mono hrm
  have tail_disj {g : ℕ} (h : r ≤ g) : Disjoint (range r) ({g} : Finset ℕ) := by
    simpa [Finset.disjoint_right] using h
  rcases mem_insert.mp hU with rfl | hU
  · rcases mem_insert.mp hV with rfl | hV
    · exact (hne rfl).elim
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp hV
      exact ⟨range r, {g}, front_eq, group_eq g, front_sub,
        singleton_subset_iff.mpr (mem_range.mpr (mem_Ico.mp hg).2), tail_disj (mem_Ico.mp hg).1⟩
  · obtain ⟨g, hg, rfl⟩ := mem_image.mp hU
    have hgs : {g} ⊆ range m := singleton_subset_iff.mpr (mem_range.mpr (mem_Ico.mp hg).2)
    rcases mem_insert.mp hV with rfl | hV
    · exact ⟨{g}, range r, group_eq g, front_eq, hgs, front_sub, (tail_disj (mem_Ico.mp hg).1).symm⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hV
      exact ⟨{g}, {u}, group_eq g, group_eq u, hgs,
        singleton_subset_iff.mpr (mem_range.mpr (mem_Ico.mp hu).2),
        disjoint_singleton.mpr fun h => hne (congrArg wrongGroup h)⟩

private theorem outer_transition (m r : ℕ) (hr : 0 < r) (hrm : r < m) :
    outerForest m (r+1) = insert (Tree.join (wrongGuide r) (wrongGroup r))
      (((outerForest m r).erase (wrongGuide r)).erase (wrongGroup r)) := by
  have hfront : wrongGuide r ∉ (Ico r m).image wrongGroup := by
    intro h
    obtain ⟨g, hg, he⟩ := mem_image.mp h
    exact outer_two_ne r g hr (mem_Ico.mp hg).1 he.symm
  have hinter : Ico r m = insert r (Ico (r+1) m) := by
    ext i
    simp only [mem_Ico, mem_insert]
    omega
  have htail : wrongGroup r ∉ (Ico (r+1) m).image wrongGroup := by
    intro h
    obtain ⟨g, hg, he⟩ := mem_image.mp h
    have hg' := (mem_Ico.mp hg).1
    have hgr := wrongGroup_injective he
    omega
  have hguide : wrongGuide (r+1) = Tree.join (wrongGuide r) (wrongGroup r) := by
    cases r with
    | zero => omega
    | succ r => rfl
  rw [outerForest, outerForest, erase_insert hfront, hinter, image_insert, erase_insert htail, hguide]

theorem outer_group_runs (m : ℕ) (hm : 0 < m) (b w : ℚ) :
    Agglomerates (groupedMatrix m b w) ((range m).image wrongGroup) (wrongGuide m) := by
  have first : (range m).image wrongGroup = outerForest m 1 := by
    have e : range m = insert 0 (Ico 1 m) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [e, image_insert, outerForest]
    rfl
  rw [first]
  have backward : ∀ n r : ℕ, 0 < r → r+n=m →
      Agglomerates (groupedMatrix m b w) (outerForest m r) (wrongGuide m) := by
    intro n
    induction n with
    | zero =>
      intro r _ he
      have hr : r = m := by omega
      subst r
      simpa [outerForest] using Agglomerates.done (d := groupedMatrix m b w) (wrongGuide m)
    | succ n ih =>
      intro r hr he
      have hlt : r < m := by omega
      have ha : wrongGuide r ∈ outerForest m r := mem_insert_self _ _
      have hb : wrongGroup r ∈ outerForest m r :=
        mem_insert_of_mem (mem_image.mpr ⟨r, mem_Ico.mpr ⟨le_rfl, hlt⟩, rfl⟩)
      have hne := outer_two_ne r r hr le_rfl
      apply Agglomerates.step ha hb hne
      · intro U hU V hV h
        obtain ⟨a, z, ea, ez, ha', hz', haZ⟩ := outer_phase_sets m r hr hlt.le _ _ ha hb hne
        obtain ⟨c, d, ec, ed, hc', hd', hcD⟩ := outer_phase_sets m r hr hlt.le U V hU hV h
        rw [mean_complete_groups m b w _ _ a z ea ez ha' hz' haZ,
          mean_complete_groups m b w U V c d ec ed hc' hd' hcD]
      · rw [← outer_transition m r hr hlt]
        exact ih (r+1) (by omega) (by omega)
  exact backward (m-1) 1 (by omega) (by omega)

theorem wrongGuide_runs (m k : ℕ) (hm : 0 < m) :
    runs m k none (wrongGuide m) ∧ runs m k (some (wrongGuide m)) (wrongGuide m) := by
  unfold runs
  rw [matrix_matching_weights, matrix_weighted_guide]
  constructor
  · apply within_group_runs _ _ _ (by positivity) (by positivity) (by push_cast; linarith)
    exact outer_group_runs m hm _ _
  · apply within_group_runs _ _ _ (by positivity) (by positivity) (by push_cast; linarith)
    exact outer_group_runs m hm _ _

end GuideQuartet
