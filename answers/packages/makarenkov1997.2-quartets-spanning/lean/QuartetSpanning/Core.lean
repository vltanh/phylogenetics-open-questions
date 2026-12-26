module

public import QuartetSpanning.Defs

@[expose] public section

open scoped BigOperators

namespace QuartetSpanning

noncomputable section

attribute [local instance] Classical.propDecidable

theorem crossing_iff_no_strict_quartet (cross alternate₁ alternate₂ : ℝ)
    (h : treeFourPoint cross alternate₁ alternate₂) :
    (alternate₁ ≤ cross ∧ alternate₂ ≤ cross) ↔
      ¬ strictResolved cross alternate₁ alternate₂ := by
  rcases h with ⟨_, h₁, h₂⟩
  constructor
  · rintro ⟨h₁', _⟩ ⟨ha, _⟩
    exact (not_lt_of_ge h₁') ha
  · intro h
    have notBoth : ¬ (cross < alternate₁ ∧ cross < alternate₂) := h
    constructor
    · by_contra! hcross
      have h₂' : alternate₂ ≤ cross := le_of_not_gt fun h' => notBoth ⟨hcross, h'⟩
      exact (not_lt_of_ge (h₁.trans (max_le le_rfl h₂'))) hcross
    · by_contra! hcross
      have h₁' : alternate₁ ≤ cross := le_of_not_gt fun h' => notBoth ⟨h', hcross⟩
      exact (not_lt_of_ge (h₂.trans (max_le le_rfl h₁'))) hcross

private theorem path_ordered_triple {α : Type*} {s : Finset α} {p : List α}
    (hp : pathOn s p) {earlier m₁ m₂ later : List α} {u v w : α}
    (h : p = earlier ++ (u :: (m₁ ++ (v :: (m₂ ++ (w :: later)))))) :
    u ∈ s ∧ v ∈ s ∧ w ∈ s ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  have wsub : List.Sublist [w] (m₂ ++ w :: later) :=
    ((List.nil_sublist later).cons_cons w).trans (List.sublist_append_right _ _)
  have vwsub : List.Sublist [v, w] (m₁ ++ v :: (m₂ ++ w :: later)) :=
    (wsub.cons_cons v).trans (List.sublist_append_right _ _)
  have uvwsub : List.Sublist [u, v, w] p := by
    rw [h]
    exact (vwsub.cons_cons u).trans (List.sublist_append_right _ _)
  have hnodup := uvwsub.nodup hp.1
  have hmem (x : α) (hx : x ∈ [u, v, w]) : x ∈ s := by
    rw [← hp.2]
    exact List.mem_toFinset.mpr (uvwsub.subset hx)
  have hne : (u ≠ v ∧ u ≠ w) ∧ v ≠ w := by simpa using hnodup
  exact ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp), hne.1.1, hne.1.2, hne.2⟩

private theorem greedy_threshold_interval {α : Type*} {g : α → α → ℝ}
    {s : Finset α} {p : List α} (hs : weightSymmetric g)
    (hu : similarityUltrametric g s) (hp : pathOn s p) (hg : greedy g p)
    (t : ℝ) (m₁ : List α) (earlier m₂ later : List α) (u v w : α)
    (h : p = earlier ++ (u :: (m₁ ++ (v :: (m₂ ++ (w :: later))))))
    (huw : t ≤ g u w) : t ≤ g u v ∧ t ≤ g v w := by
  induction m₁ generalizing earlier u with
  | nil =>
      rcases path_ordered_triple hp h with ⟨hu', hv, hw, huv, huw', hvw⟩
      have hnext := hg earlier (m₂ ++ w :: later) u v w (by simpa using h) (by simp)
      have ht := huw.trans hnext
      have hh := hu v hv u hu' w hw huv.symm hvw huw'
      rw [hs v u] at hh
      exact ⟨ht, (le_min ht huw).trans hh⟩
  | cons x m ih =>
      have h' : p = earlier ++ (u :: ([] ++ (x ::
          ((m ++ (v :: m₂)) ++ (w :: later))))) := by
        simpa [List.append_assoc] using h
      rcases path_ordered_triple hp h' with ⟨hu', hx, hw, hux, huw', hxw⟩
      have hnext := hg earlier ((m ++ v :: m₂) ++ w :: later)
        u x w (by simpa using h') (by simp)
      have ht := huw.trans hnext
      have hh := hu x hx u hu' w hw hux.symm hxw huw'
      rw [hs x u] at hh
      have ht' := (le_min ht huw).trans hh
      have hrest : p = (earlier ++ [u]) ++
          (x :: (m ++ (v :: (m₂ ++ (w :: later))))) := by
        simpa [List.append_assoc] using h
      obtain ⟨hxv, hvw⟩ := ih (earlier ++ [u]) x hrest ht'
      obtain ⟨_, hv, _, hxv', _, _⟩ := path_ordered_triple hp hrest
      obtain ⟨_, _, _, huv, _, _⟩ := path_ordered_triple hp h
      exact ⟨(le_min ht hxv).trans (hu u hu' x hx v hv hux huv hxv'), hvw⟩

theorem greedy_iff_intervals {α : Type*} (g : α → α → ℝ)
    (s : Finset α) (p : List α) (hs : weightSymmetric g)
    (hu : similarityUltrametric g s) (hp : pathOn s p) :
    greedy g p ↔ thresholdIntervals g p := by
  constructor
  · intro hg earlier m₁ m₂ later u v w t h ht
    exact greedy_threshold_interval hs hu hp hg t m₁ earlier m₂ later u v w h ht
  · intro hi earlier suffix u v w h hw
    rcases List.mem_cons.mp hw with (rfl | hw')
    · exact le_rfl
    · obtain ⟨middle, later, rfl⟩ := List.mem_iff_append.mp hw'
      exact (hi earlier [] middle later u v w (g u w) (by simpa using h) le_rfl).1

theorem triple_greedy_max_iff {α : Type*} (g : α → α → ℝ) (s : Finset α)
    (hs : weightSymmetric g) :
    similarityUltrametric g s ↔ allGreedyTriplesMax g s := by
  constructor
  · intro hu x hx y hy z hz hxy hxz hyz hgreedy
    have h := hu y hy x hx z hz hxy.symm hyz hxz
    rw [hs y x, min_eq_right hgreedy] at h
    constructor <;> linarith
  · intro ht x hx y hy z hz hxy hxz hyz
    rcases le_total (g y z) (g y x) with h | h
    · have hh := (ht y hy x hx z hz hxy.symm hyz hxz h).2
      rw [hs y x] at h hh
      rw [min_eq_right h]
      linarith
    · have hh := (ht y hy z hz x hx hyz hxy.symm hxz.symm h).2
      rw [hs y x] at h hh
      rw [hs z x] at hh
      rw [min_eq_left h]
      linarith

theorem stable_greedy {α : Type*} (d d₀ : α → α → ℝ) (s : Finset α) (r : α)
    (p : List α) (eps gap : ℝ) (_hr : r ∉ s) (hp : pathOn s p)
    (hgap : strictGaps (anchored d₀ r) s gap)
    (herr : ∀ x y : α, |d x y - d₀ x y| ≤ eps)
    (hsmall : eps < gap / 2) (hg : greedy (anchored d r) p) :
    greedy (anchored d₀ r) p := by
  intro earlier suffix u v w h hw
  rcases List.mem_cons.mp hw with (rfl | hw')
  · exact le_rfl
  · obtain ⟨middle, later, rfl⟩ := List.mem_iff_append.mp hw'
    rcases path_ordered_triple hp (by simpa using h : p =
      earlier ++ (u :: ([] ++ (v :: (middle ++ (w :: later)))))) with
      ⟨hu, hv, hw, huv, huw, hvw⟩
    by_contra! hcontr
    have hstrict := hgap u hu w hw v hv huw huv hvw.symm hcontr
    have hobs := hg earlier (middle ++ w :: later) u v w h (by simp)
    have hv' := (abs_le.mp (herr r v)).2
    have hw' := (abs_le.mp (herr r w)).1
    have huv' := (abs_le.mp (herr u v)).1
    have huw' := (abs_le.mp (herr u w)).2
    unfold anchored at hstrict hobs
    linarith

theorem nearest_region_cut {α : Type*} (d : α → α → ℝ) (side : α → Prop)
    (u v a b : α)
    (hleft : ∀ x, side x → d a u ≤ d x u)
    (hright : ∀ y, ¬ side y → d v b ≤ d v y)
    (hedge : d a b = d a u + d u v + d v b)
    (hpath : ∀ x y, side x → ¬ side y → d x y = d x u + d u v + d v y) :
    ∀ x y, side x → ¬ side y → d a b ≤ d x y := by
  intro x y hx hy
  rw [hedge, hpath x y hx hy]
  linarith [hleft x hx, hright y hy]

end

end QuartetSpanning
