import LossSpecies.Defs

set_option autoImplicit false

namespace LossSpecies

open Finset

private theorem charge_mono {A B : Taxa} (sub : A ⊆ B) : charge A ≤ charge B := by
  unfold charge
  split_ifs with ha hb hb
  · omega
  · omega
  · exfalso
    exact ha (Finset.subset_empty.mp (hb ▸ sub))
  · omega

private theorem restrict_charge (P A K : Taxa) :
    charge ((P ∩ K) \ (A ∩ K)) ≤ charge (P \ A) := by
  apply charge_mono
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
  tauto

theorem capacity_contains {t : PCC} {P : Taxa} {n : ℕ} {exactDups : Bool}
    (h : CapacityHistory exactDups t P n) : t.support ⊆ P := by
  induction h with
  | exit D P covers => exact covers
  | split l r P retained L R a b sub union _ _ _ il ir =>
    exact (Finset.union_subset_union il ir).trans (union ▸ sub : L ∪ R ⊆ P)
  | duplication l r P retained a b sub _ _ _ il ir =>
    exact (Finset.union_subset il ir).trans sub

/-- Forgetting unused taxa preserves a capacity history and can only decrease its cost. -/
theorem restrict_capacity_history {t : PCC} {P : Taxa} {n : ℕ} {exactDups : Bool}
    (h : CapacityHistory exactDups t P n) (K : Taxa) (covers : t.support ⊆ K) :
    ∃ m ≤ n, CapacityHistory exactDups t (P ∩ K) m := by
  induction h with
  | exit D P original =>
    have inc : D ⊆ P ∩ K := Finset.subset_inter original covers
    have same : D ∩ K = D := Finset.inter_eq_left.mpr covers
    refine ⟨_, ?_, CapacityHistory.exit D (P ∩ K) inc⟩
    simpa only [same] using restrict_charge P D K
  | split l r P retained L R a b subset union separate hl hr il ir =>
    have coverL : l.support ⊆ K := Finset.subset_union_left.trans covers
    have coverR : r.support ⊆ K := Finset.subset_union_right.trans covers
    obtain ⟨a', ha, hl'⟩ := il coverL
    obtain ⟨b', hb, hr'⟩ := ir coverR
    have merged : (L ∩ K) ∪ (R ∩ K) = retained ∩ K := by
      rw [← union]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    have disj : Disjoint (L ∩ K) (R ∩ K) := separate.mono Finset.inter_subset_left Finset.inter_subset_left
    refine ⟨_, ?_, CapacityHistory.split l r (P ∩ K) (retained ∩ K) (L ∩ K) (R ∩ K)
      a' b' (Finset.inter_subset_inter_right subset) merged disj hl' hr'⟩
    linarith [restrict_charge P retained K]
  | duplication l r P retained a b subset needed hl hr il ir =>
    obtain ⟨a', ha, hl'⟩ := il (Finset.subset_union_left.trans covers)
    obtain ⟨b', hb, hr'⟩ := ir (Finset.subset_union_right.trans covers)
    refine ⟨_, ?_, CapacityHistory.duplication l r (P ∩ K) (retained ∩ K) a' b'
      (Finset.inter_subset_inter_right subset) needed hl' hr'⟩
    linarith [restrict_charge P retained K]

/-- A duplication with disjoint daughter supports can be replaced by a split without increasing loss cost. -/
theorem normalize_capacity_history {t : PCC} {P : Taxa} {n : ℕ}
    (h : CapacityHistory false t P n) : ∃ m ≤ n, CapacityHistory true t P m := by
  have normalize {t : PCC} {P : Taxa} {n : ℕ} {flag : Bool}
      (h : CapacityHistory flag t P n) : ∃ m ≤ n, CapacityHistory true t P m := by
    induction h with
    | exit D P sub => exact ⟨_, le_rfl, CapacityHistory.exit D P sub⟩
    | split l r P retained L R a b sub union separate _ _ il ir =>
      obtain ⟨a', ha, left⟩ := il
      obtain ⟨b', hb, right⟩ := ir
      exact ⟨_, by linarith, CapacityHistory.split l r P retained L R a' b' sub union separate left right⟩
    | duplication l r P retained a b sub _ hl hr il ir =>
      obtain ⟨a', ha, left⟩ := il
      obtain ⟨b', hb, right⟩ := ir
      by_cases disj : Disjoint l.support r.support
      · have incL := capacity_contains hl
        have incR := capacity_contains hr
        have coversR : r.support ⊆ retained \ l.support :=
          fun x hx => Finset.mem_sdiff.mpr ⟨incR hx, fun hit => Finset.disjoint_left.mp disj hit hx⟩
        obtain ⟨c, hc, left'⟩ := restrict_capacity_history left l.support Subset.rfl
        obtain ⟨d, hd, right'⟩ := restrict_capacity_history right (retained \ l.support) coversR
        rw [Finset.inter_eq_right.mpr incL] at left'
        rw [Finset.inter_eq_right.mpr Finset.sdiff_subset] at right'
        have union : l.support ∪ (retained \ l.support) = retained := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (hl | ⟨hr, _⟩)
            · exact incL hl
            · exact hr
          · intro hx
            by_cases hl : x ∈ l.support
            · exact Or.inl hl
            · exact Or.inr ⟨hx,hl⟩
        refine ⟨_, by linarith, CapacityHistory.split l r P retained l.support (retained \ l.support)
          c d sub union (Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁) left' right'⟩
      · exact ⟨_, by linarith, CapacityHistory.duplication l r P retained a' b' sub (fun _ => disj) left right⟩
  exact normalize h


private theorem removed_equals_missing_removed (P retained needed : Taxa) (cover : needed ⊆ retained) :
    (P \ needed) \ (retained \ needed) = P \ retained := by
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hp, hn⟩, h⟩
    exact ⟨hp, fun hr => h ⟨hr, hn⟩⟩
  · rintro ⟨hp, hr⟩
    exact ⟨⟨hp, fun hn => hr (cover hn)⟩, fun h => hr h.1⟩

private theorem capacity_history_at_pcc {t : PCC} {P : Taxa} {n : ℕ}
    (h : CapacityHistory true t P n) : History t (P \ t.support) n := by
  induction h with
  | exit D P _ => exact History.exit (P \ D) D
  | split l r P retained L R a b sub union disj hl hr il ir =>
    let F := P \ (l.support ∪ r.support)
    let Y := retained \ (l.support ∪ r.support)
    let L' := L \ l.support
    have sl := capacity_contains hl
    have sr := capacity_contains hr
    have contain : l.support ∪ r.support ⊆ retained := union ▸ Finset.union_subset_union sl sr
    have onlyL : Disjoint L r.support := disj.mono_right sr
    have onlyR : Disjoint l.support R := disj.mono_left sl
    have sep : Disjoint l.support r.support := disj.mono sl sr
    have ysub : Y ⊆ F := fun _ hx => Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    have left : L' ⊆ Y := by
      unfold L' Y
      rw [← union]
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      have outside := fun hr => Finset.disjoint_left.mp onlyL hx.1 hr
      tauto
    have right : Y \ L' = R \ r.support := by
      unfold Y L'
      rw [← union]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have disjX : x ∈ L → x ∈ R → False := fun h₁ h₂ => Finset.disjoint_left.mp disj h₁ h₂
      have noLeft : x ∈ l.support → x ∈ R → False := fun h₁ h₂ => Finset.disjoint_left.mp onlyR h₁ h₂
      tauto
    change History (.fork l r) F (charge (P \ retained) + a + b)
    rw [← removed_equals_missing_removed P retained _ contain]
    exact History.split l r F Y L' a b sep ysub left il (right.symm ▸ ir)
  | duplication l r P retained a b sub needed hl hr il ir =>
    let F := P \ (l.support ∪ r.support)
    let Y := retained \ (l.support ∪ r.support)
    have sl := capacity_contains hl
    have sr := capacity_contains hr
    have cover : l.support ∪ r.support ⊆ retained := Finset.union_subset sl sr
    have atLeft : (Y ∪ r.support) \ l.support = retained \ l.support := by
      unfold Y
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have inc := sr (x := x)
      tauto
    have atRight : (Y ∪ l.support) \ r.support = retained \ r.support := by
      unfold Y
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have inc := sl (x := x)
      tauto
    change History (.fork l r) F (charge (P \ retained) + a + b)
    rw [← removed_equals_missing_removed P retained _ cover]
    have ysub : Y ⊆ F := fun _ hx => Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    exact History.duplication l r F Y a b (needed rfl) ysub
      (atLeft.symm ▸ il) (atRight.symm ▸ ir)

private theorem added_charge (X P retained : Taxa) :
    charge (X \ retained) ≤ charge (P \ retained) + charge (X \ P) := by
  by_cases first : P \ retained = ∅
  · by_cases second : X \ P = ∅
    · have hp := Finset.sdiff_eq_empty_iff_subset.mp first
      have hx := Finset.sdiff_eq_empty_iff_subset.mp second
      simp [charge, first, second, Finset.sdiff_eq_empty_iff_subset.mpr (hx.trans hp)]
    · unfold charge
      split_ifs <;> omega
  · unfold charge
    split_ifs <;> omega

private theorem enlarge_capacity {t : PCC} {P X : Taxa} {n : ℕ} {flag : Bool}
    (h : CapacityHistory flag t P n) (sub : P ⊆ X) :
    ∃ m ≤ n + charge (X \ P), CapacityHistory flag t X m := by
  cases h with
  | exit D P old => exact ⟨_, added_charge X P D, CapacityHistory.exit D X (old.trans sub)⟩
  | split l r P retained L R a b subset union separate hl hr =>
    exact ⟨_, by linarith [added_charge X P retained],
      CapacityHistory.split l r X retained L R a b (subset.trans sub) union separate hl hr⟩
  | duplication l r P retained a b subset needed hl hr =>
    exact ⟨_, by linarith [added_charge X P retained],
      CapacityHistory.duplication l r X retained a b (subset.trans sub) needed hl hr⟩

/-- A flattened capacity history gives a literal PCC history, with at most one extra origin charge. -/
theorem capacity_star_history {t : PCC} {P X : Taxa} {n : ℕ}
    (h : CapacityHistory false t P n) (sub : P ⊆ X) :
    ∃ m ≤ n + charge (X \ P), History t (X \ t.support) m := by
  obtain ⟨c, cle, normalized⟩ := normalize_capacity_history h
  obtain ⟨m, mle, expanded⟩ := enlarge_capacity normalized sub
  exact ⟨m, mle.trans (Nat.add_le_add_right cle _), capacity_history_at_pcc expanded⟩

/-- Each literal PCC recurrence has an attaining least-cost history. -/
theorem literal_history_minimum (t : PCC) (F : Taxa) :
    ∃ n, History t F n ∧ ∀ m, History t F m → n ≤ m := by
  classical
  have exists_history (t : PCC) (F : Taxa) : ∃ n, History t F n := by
    induction t generalizing F with
    | exit D => exact ⟨_, History.exit F D⟩
    | fork l r il ir =>
      by_cases separate : Disjoint l.support r.support
      · obtain ⟨a, ha⟩ := il ∅
        obtain ⟨b, hb⟩ := ir (∅ \ ∅)
        exact ⟨_, History.split l r F ∅ ∅ a b separate (empty_subset F) (empty_subset ∅) ha hb⟩
      · obtain ⟨a, ha⟩ := il ((∅ ∪ r.support) \ l.support)
        obtain ⟨b, hb⟩ := ir ((∅ ∪ l.support) \ r.support)
        exact ⟨_, History.duplication l r F ∅ a b separate (empty_subset F) ha hb⟩
  exact ⟨Nat.find (exists_history t F), Nat.find_spec (exists_history t F),
    fun _ h => Nat.find_min' (exists_history t F) h⟩

end LossSpecies
