module

public import BlobLevels.GridDefs

@[expose] public noncomputable section

open BlobLevels Finset
open scoped Classical

namespace BlobLevelsProof

lemma round_beta_down {E : Type*} (score : E → ℝ) (grid : Finset ℝ)
    (beta snap : ℝ) (hgrid : ∀ e, score e ∈ grid)
    (hle : snap ≤ beta) (hmax : ∀ g ∈ grid, g ≤ beta → g ≤ snap) :
    ∀ e, starSurvives (score e) beta ↔ starSurvives (score e) snap := by
  exact fun e => ⟨hmax _ (hgrid e),fun h => le_trans h hle⟩

lemma round_alpha_up {I : Type*} (score : I → ℝ) (grid : Finset ℝ)
    (alpha snap : ℝ) (hgrid : ∀ i, score i ∈ grid)
    (hle : alpha ≤ snap) (hmin : ∀ g ∈ grid, alpha ≤ g → snap ≤ g) :
    ∀ i, t1Rejects (score i) alpha ↔ t1Rejects (score i) snap := by
  exact fun i => ⟨fun h => lt_of_lt_of_le h hle,
    fun h => lt_of_not_ge fun h' => (hmin _ (hgrid i) h').not_gt h⟩

lemma floor_mem (a : Axis) (x : ℝ) : a.floor x ∈ a.nodes := by
  unfold Axis.floor
  split
  · exact (mem_filter.mp (max'_mem _ _)).1
  exact min'_mem _ _

lemma floor_above (a : Axis) {p x : ℝ} (hp : p ∈ a.nodes) (h : p ≤ x) :
    p ≤ a.floor x ∧ a.floor x ≤ x := by
  have hp' : p ∈ a.nodes.filter (· ≤ x) := mem_filter.mpr ⟨hp,h⟩
  unfold Axis.floor
  rw [dite_eq_left ⟨p,hp'⟩]
  exact ⟨le_max' _ p hp',(mem_filter.mp (max'_mem (a.nodes.filter (· ≤ x)) _)).2⟩

lemma floor_fallback (a : Axis) (x : ℝ) :
    a.floor x ≤ x ∨ a.floor x = a.nodes.min' a.nonempty := by
  unfold Axis.floor
  split
  · exact .inl (mem_filter.mp (max'_mem (a.nodes.filter (· ≤ x)) _)).2
  exact .inr rfl

lemma floor_mono (a : Axis) : Monotone a.floor := by
  intro x y h
  rcases floor_fallback a x with h'|h'
  · exact (floor_above a (floor_mem a x) (h'.trans h)).1
  rw [h']
  exact min'_le _ _ (floor_mem _ _)

lemma floor_inside (a : Axis) {b : Band} (he : a.ends b) {x : ℝ} (hx : inside b x) :
    inside b (a.floor x) := by
  refine ⟨a.interior _ (floor_mem a x),fun l r hb => ?_⟩
  have h := floor_above a (he _ _ hb).1 (hx.2 _ _ hb).1
  exact ⟨h.1,h.2.trans (hx.2 _ _ hb).2⟩

lemma floor_test (a : Axis) {b : Band} (he : a.ends b) {x : ℝ} (hx : inside b x)
    (p : ℝ) (hp : a.has b p) : p ≤ a.floor x ↔ p ≤ x := by
  have hi := a.interior _ (floor_mem a x)
  by_cases h : p ∈ Set.Ioo (0:ℝ) 1
  · obtain ⟨hmem,hmin⟩ := hp h
    refine ⟨fun h' => ?_,fun h' => (floor_above a hmem h').1⟩
    cases hb : b with
    | none =>
      rcases floor_fallback a x with hm|hm
      · exact h'.trans hm
      exact ((hmin hb).not_ge (hm ▸ h')).elim
    | some v =>
      exact h'.trans (floor_above a (he _ _ hb).1 (hx.2 _ _ hb).1).2
  simp only [Set.mem_Ioo] at h
  have := hx.1
  grind

lemma flip_inside {b : Band} {x : ℝ} : inside (flipBand b) (1-x) ↔ inside b x := by
  cases b with
  | none => simp [inside,flipBand]; constructor <;> intro h <;> constructor <;> linarith
  | some v =>
    obtain ⟨l,r⟩ := v
    simp [inside,flipBand]
    grind

lemma pick_eq (late : Bool) (a a' : ℝ) (zs : List Step)
    (ht : ∀ z ∈ zs, z.1 < a' ↔ z.1 < a) (fallback : Edges) :
    pick late a' zs fallback = pick late a zs fallback := by
  induction zs generalizing fallback with
  | nil => rfl
  | cons z zs ih =>
    have ht' := ih (fun w hw => ht w (by simp [hw]))
    simp only [pick,ht z List.mem_cons_self,ht']

lemma snap_mono (g : Grid) : Monotone g.snap := by
  intro x y h
  exact ⟨sub_le_sub_left (floor_mono g.comp (sub_le_sub_left h.1 1)) 1,
    floor_mono g.beta h.2⟩

lemma snap_permits {g : Grid} {b : Batch} (hg : g.covers b) {u : Levels}
    (hu : b.permits u) : b.permits (g.snap u) := by
  refine ⟨flip_inside.mp ?_,floor_inside _ hg.2.1 hu.2⟩
  simp only [Grid.snap,sub_sub_cancel]
  exact floor_inside _ hg.1 (flip_inside.mpr hu.1)

lemma snap_keeps {g : Grid} {b : Batch} (hg : g.covers b) {u : Levels}
    (hu : b.permits u) {s : Scenario} (hs : s ∈ b.data) :
    s.keep (g.snap u).2 = s.keep u.2 := by
  exact filter_congr fun e he => floor_test _ hg.2.1 hu.2 _ ((hg.2.2 _ hs).1 e he)

lemma snap_selection (g : Grid) (b : Batch) (late : Bool) (u : Levels)
    (hg : g.covers b) (hu : b.permits u) (s : Scenario) (hs : s ∈ b.data) :
    s.selection late (g.snap u) = s.selection late u := by
  have h := snap_keeps hg hu hs
  unfold Scenario.selection
  dsimp only
  rw [← h]
  apply pick_eq
  intro z hz
  have hval := (hg.2.2 _ hs).2 _ (floor_mem g.beta u.2) (snap_permits hg hu).2 z hz
  have ht := floor_test g.comp hg.1 (flip_inside.mpr hu.1) _ hval
  simp only [Grid.snap]
  grind

lemma snap_state (g : Grid) (u : Levels) :
    g.snap u ∈ g.states := by
  exact mem_product.mpr ⟨mem_image.mpr ⟨_,floor_mem g.comp (1-u.1),rfl⟩,floor_mem g.beta u.2⟩

lemma snap_risk (g : Grid) (b : Batch) (late : Bool) (u : Levels)
    (hg : g.covers b) (hu : b.permits u) :
    b.risk late (g.snap u) = b.risk late u := by
  unfold Batch.risk
  congr 2
  apply List.map_congr_left
  intro s hs
  rw [snap_selection _ _ _ _ hg hu _ hs]

end BlobLevelsProof
