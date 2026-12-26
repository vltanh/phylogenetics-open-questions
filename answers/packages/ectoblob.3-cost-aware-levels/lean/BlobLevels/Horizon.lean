module

public import BlobLevels.Grid

@[expose] public noncomputable section

open BlobLevels Set Filter

namespace BlobLevelsProof

private lemma ordered_floor (a b : Axis) (r s : Band) (ha : a.ends r) (hb : b.ends s)
    (hr : r ≠ none)
    (h : ∀ p ∈ a.nodes, inside r p → inside s p → p ∈ b.nodes)
    (x y : ℝ) (hx : inside r x) (hy : inside s y) (hle : x ≤ y) :
    a.floor x ≤ b.floor y := by
  obtain ⟨⟨l,d⟩,e⟩ := Option.ne_none_iff_exists'.mp hr
  have hxy := ((floor_above a (ha _ _ e).1 (hx.2 _ _ e).1).2).trans hle
  by_contra! hn
  have h' := floor_inside a ha hx
  have hh : inside s (a.floor x) := by
    refine ⟨h'.1,fun i j hband => ?_⟩
    exact ⟨((floor_inside b hb hy).2 _ _ hband).1.trans hn.le,
      hxy.trans (hy.2 _ _ hband).2⟩
  exact hn.not_ge (floor_above b (h _ (floor_mem _ _) h' hh) hxy).1

theorem ordered_snap (b c : Batch) (g h : Grid) (hg : g.covers b) (hh : h.covers c)
    (ha : b.alpha ≠ none) (hb : c.beta ≠ none)
    (hα : ∀ x ∈ g.comp.nodes, inside (flipBand b.alpha) x →
      inside (flipBand c.alpha) x → x ∈ h.comp.nodes)
    (hβ : ∀ x ∈ h.beta.nodes, inside c.beta x → inside b.beta x → x ∈ g.beta.nodes)
    (u v : Levels) (hu : c.permits u) (hv : b.permits v) (hle : u ≤ v) :
    h.snap u ≤ g.snap v := by
  have hc : flipBand b.alpha ≠ none := by simp [flipBand,ha]
  refine ⟨sub_le_sub_left ?_ 1, ordered_floor _ _ _ _ hh.2.1 hg.2.1 hb hβ _ _ hu.2 hv.2 hle.2⟩
  exact ordered_floor _ _ _ _ hg.1 hh.1 hc hα _ _ (flip_inside.mpr hv.1)
    (flip_inside.mpr hu.1) (sub_le_sub_left hle.1 1)

theorem infinite_schedule (bs : ℕ → Batch) (late : Bool) (g : ℕ → Grid)
    (hg : ∀ n, (g n).covers (bs n))
    (hsnap : ∀ n u v, (bs (n+1)).permits u → (bs n).permits v →
      u ≤ v → (g (n+1)).snap u ≤ (g n).snap v)
    (cap : ℕ → ℝ) (hs : Summable cap)
    (hc : ∀ n u, (bs n).permits u → |(bs n).risk late u| ≤ cap n)
    (w : ℕ → Levels) (hw : Antitone w) (hp : ∀ n, (bs n).permits (w n)) :
    ∃ x : ℕ → Levels, Antitone x ∧ (∀ n, (bs n).permits (x n) ∧ x n ∈ (g n).states) ∧
      ∀ y : ℕ → Levels, Antitone y → (∀ n, (bs n).permits (y n)) →
        (∑' n, (bs n).risk late (x n)) ≤ ∑' n, (bs n).risk late (y n) := by
  let A (n : ℕ) : Set Levels := {u | u ∈ (g n).states ∧ (bs n).permits u}
  have hfin (n) : (A n).Finite :=
    ((g n).states.finite_toSet).subset fun _ hu => hu.1
  let S := (Set.univ.pi A) ∩ {x : ℕ → Levels | Antitone x}
  have hcl : IsClosed {x : ℕ → Levels | Antitone x} := by
    have eq : {x : ℕ → Levels | Antitone x} =
        ⋂ n : ℕ, {x : ℕ → Levels | x (n+1) ≤ x n} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h n => h (Nat.le_succ _),antitone_nat_of_succ_le⟩
    rw [eq]
    exact isClosed_iInter fun n => isClosed_le (continuous_apply (n+1)) (continuous_apply n)
  have hcompact : IsCompact S :=
    (isCompact_univ_pi fun i => (hfin i).isCompact).inter_right hcl
  let snap (y : ℕ → Levels) (n : ℕ) := (g n).snap (y n)
  have hmem (y : ℕ → Levels) (hy : Antitone y) (hpy : ∀ n, (bs n).permits (y n)) :
      snap y ∈ S := by
    refine ⟨fun n _ => ⟨snap_state _ _, snap_permits (hg n) (hpy n)⟩,?_⟩
    exact antitone_nat_of_succ_le fun n => hsnap n _ _ (hpy _) (hpy _) (hy (Nat.le_succ n))
  have hcont : ContinuousOn (fun x : ℕ → Levels => ∑' n, (bs n).risk late (x n)) S := by
    refine continuousOn_tsum (f := fun n (x : ℕ → Levels) => (bs n).risk late (x n)) ?_ hs ?_
    · intro n
      exact ((hfin n).continuousOn ((bs n).risk late)).comp (continuous_apply n).continuousOn
        (fun _ hx => hx.1 n (mem_univ _))
    intro n x hx
    rw [Real.norm_eq_abs]
    exact hc n _ (hx.1 n (mem_univ _)).2
  obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn ⟨_,hmem w hw hp⟩ hcont
  refine ⟨x,hx.2,fun n => (hx.1 n (mem_univ _)).symm,?_⟩
  intro y hy hpy
  apply le_trans (hmin (hmem y hy hpy))
  exact le_of_eq (tsum_congr (fun n => snap_risk _ _ _ _ (hg n) (hpy n)))

theorem prefix_regret (bs : ℕ → Batch) (late : Bool) (cap : ℕ → ℝ) (hs : Summable cap)
    (hc : ∀ n u, (bs n).permits u → 0 ≤ (bs n).risk late u ∧ (bs n).risk late u ≤ cap n)
    (x y : ℕ → Levels) (hx : ∀ n, (bs n).permits (x n)) (hy : ∀ n, (bs n).permits (y n))
    (N : ℕ) (h : ∑ n ∈ Finset.range N, (bs n).risk late (x n) ≤
      ∑ n ∈ Finset.range N, (bs n).risk late (y n)) :
    (∑' n, (bs n).risk late (x n)) ≤
      (∑' n, (bs n).risk late (y n)) + ∑' n, cap (n+N) := by
  have sx : Summable (fun n => (bs n).risk late (x n)) :=
    hs.of_nonneg_of_le (fun n => (hc n _ (hx n)).1) (fun n => (hc n _ (hx n)).2)
  have sy : Summable (fun n => (bs n).risk late (y n)) :=
    hs.of_nonneg_of_le (fun n => (hc n _ (hy n)).1) (fun n => (hc n _ (hy n)).2)
  have ht := (summable_nat_add_iff N).mpr sx
  have hb := (summable_nat_add_iff N).mpr hs
  have ht' := ht.tsum_le_tsum (fun n => (hc (n+N) _ (hx _)).2) hb
  have hy' : 0 ≤ ∑' n, (bs (n+N)).risk late (y (n+N)) := tsum_nonneg fun n => (hc _ _ (hy _)).1
  rw [← sx.sum_add_tsum_nat_add N, ← sy.sum_add_tsum_nat_add N]
  exact add_le_add (h.trans (le_add_of_nonneg_right hy')) ht'

end BlobLevelsProof
