module

public import CoopSplitRefinement.Chains

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

namespace Plan

variable (P : Plan m) (j : Fin P.graph.length) {k : ℕ}

def bound (w : Fin m → ℝ≥0) (y x : ℕ) (c : ℝ≥0) : Prop :=
  ∃ d, PathWeight P.graph w x y d ∧ d ≤ c

def via (w : Fin m → ℝ≥0) (y k : ℕ) (c : ℝ≥0) : Prop :=
  (∃ d, PathWeight P.graph w (P.source j) y d ∧ P.pref j w k + d ≤ c) ∨
  (∃ d, PathWeight P.graph w (P.sink j) y d ∧ P.suff j w k + d ≤ c)

def certificate (w : Fin m → ℝ≥0) (y x : ℕ) (c : ℝ≥0) : Prop :=
  (x < P.base → P.bound w y x c) ∧
  ∀ i l, l ≤ P.size i → P.node i l = x → P.via i w y l c

lemma old_cert (hx : x < P.base) (d : P.bound w y x c) : P.certificate w y x c := by
  refine ⟨fun _ => d, ?_⟩
  intro i l hl e
  obtain ⟨z, p, h⟩ := d
  by_cases h0 : l = 0
  · subst l
    rw [P.first] at e
    exact .inl ⟨z, e.symm ▸ p, by simpa [pref]⟩
  by_cases h1 : l = P.size i
  · subst l
    rw [P.last] at e
    exact .inr ⟨z, e.symm ▸ p, by simpa [suff]⟩
  have h2 := P.middle_high i ⟨Nat.pos_of_ne_zero h0, lt_of_le_of_ne hl h1⟩
  omega

lemma via_cert (hk : k ≤ P.size j) (d : P.via j w y k c) :
    P.certificate w y (P.node j k) c := by
  have e : LabelStep P.graph (P.source j) (P.sink j) (P.graph.get j).labels :=
    ⟨_, P.graph.get_mem j, rfl, .inl ⟨rfl, rfl⟩⟩
  by_cases h0 : k = 0
  · subst k
    rw [P.first]
    apply P.old_cert (P.old j).1
    rcases d with ⟨z, p, h⟩ | ⟨z, p, h⟩
    · exact ⟨z, p, by simpa [pref] using h⟩
    · refine ⟨_, e.path.join p, ?_⟩
      rw [← P.part j 0, show P.pref j w 0 = 0 by simp [pref], zero_add]
      exact h
  by_cases h1 : k = P.size j
  · subst k
    rw [P.last]
    apply P.old_cert (P.old j).2
    rcases d with ⟨z, p, h⟩ | ⟨z, p, h⟩
    · refine ⟨_, e.flip.path.join p, ?_⟩
      rw [← P.part j (P.size j), show P.suff j w (P.size j) = 0 by simp [suff], add_zero]
      exact h
    · exact ⟨z, p, by simpa [suff] using h⟩
  have mid := And.intro (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hk h1)
  have high := P.middle_high j mid
  refine ⟨fun low => (not_lt_of_ge high low).elim, ?_⟩
  intro i l hl e
  have bot := (P.old i).1
  have top := (P.old i).2
  by_cases h0' : l = 0
  · subst l; rw [P.first] at e; omega
  by_cases h1' : l = P.size i
  · subst l; rw [P.last] at e; omega
  obtain ⟨rfl, rfl⟩ :=
    P.middle_unique ⟨Nat.pos_of_ne_zero h0', lt_of_le_of_ne hl h1'⟩ mid e
  exact d

lemma back (hk : k < P.size j) (d : P.via j w y (k+1) c) :
    P.via j w y k (w (P.order j)[k] + c) := by
  rcases d with ⟨z, p, h⟩ | ⟨z, p, h⟩
  · refine .inl ⟨z, p, ?_⟩
    rw [P.pref_succ j hk, add_comm _ (w _), add_assoc] at h
    exact le_trans (le_add_self.trans h) le_add_self
  · refine .inr ⟨z, p, ?_⟩
    rw [P.suff_succ j hk, add_assoc]
    exact add_le_add le_rfl h

lemma forward (hk : k < P.size j) (d : P.via j w y k c) :
    P.via j w y (k+1) (w (P.order j)[k] + c) := by
  rcases d with ⟨z, p, h⟩ | ⟨z, p, h⟩
  · refine .inl ⟨z, p, ?_⟩
    rw [P.pref_succ j hk, add_comm _ (w _), add_assoc]
    exact add_le_add le_rfl h
  · refine .inr ⟨z, p, ?_⟩
    rw [P.suff_succ j hk, add_assoc] at h
    exact le_trans (le_add_self.trans h) le_add_self

lemma certify (hy : y < P.base) (p : PathWeight P.result w x y c) :
    P.certificate w y x c := by
  induction p with
  | nil x => exact P.old_cert hy ⟨0, .nil _, le_rfl⟩
  | @cons x t y tags c e _ ih =>
    obtain ⟨f, hf, rfl, h⟩ := e
    obtain ⟨i, l, hl, rfl⟩ := (P.member f).mp hf
    simp only [sum_singleton]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact P.via_cert i hl.le (P.back i hl ((ih hy).2 i _ hl rfl))
    · exact P.via_cert i hl (P.forward i hl ((ih hy).2 i _ hl.le rfl))

lemma project (hx : x < P.base) (hy : y < P.base) (p : PathWeight P.result w x y c) :
    ∃ d, PathWeight P.graph w x y d ∧ d ≤ c := (P.certify hy p).1 hx

lemma order_distance (hx : x < P.base) (hy : y < P.base) :
    IsDistance P.result w x y c ↔ IsDistance P.graph w x y c := by
  constructor
  · intro h
    obtain ⟨d, p, hd⟩ := P.project hx hy h.1
    have he := le_antisymm hd (h.2 (P.lift p))
    exact ⟨he ▸ p, fun _ r => h.2 (P.lift r)⟩
  · intro h
    refine ⟨P.lift h.1, ?_⟩
    intro d r
    obtain ⟨_, p, e⟩ := P.project hx hy r
    exact le_trans (h.2 p) e

lemma attach (s : Fin m) (h : x ∈ vertices P.result) :
    ∃ u, u ∈ vertices P.graph ∧ u < P.base ∧ Reach (without P.result s) x u := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  obtain ⟨i, l, hl, rfl⟩ := (P.member e).mp he
  have aux (k : ℕ) (hk : k ≤ P.size i) :
      ∃ u, u ∈ vertices P.graph ∧ u < P.base ∧ Reach (without P.result s) (P.node i k) u := by
    have nd : ((P.order i).take k ++ (P.order i).drop k).Nodup := by
      rw [List.take_append_drop]
      exact (P.valid i).1
    have empty {t : List (Fin m)} (h : s ∉ t) : (t.map (mark s)).sum = 0 := by
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hn : b ≠ s := by rintro rfl; exact h hb
      exact ite_eq_right hn
    by_cases hs : s ∈ (P.order i).take k
    · have hn : s ∉ (P.order i).drop k :=
        fun h' => (List.nodup_append.mp nd).2.2 s hs s h' rfl
      have r := P.from_node (w := mark s) i hk
      rw [suff, empty hn] at r
      refine ⟨_, ?_, (P.old i).2, cut_zero.mpr r⟩
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, P.graph.get_mem i, by simp [sink]⟩)
    · have r := P.to_node (w := mark s) i hk
      rw [pref, empty hs] at r
      refine ⟨_, ?_, (P.old i).1, cut_zero.mpr r.flip⟩
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, P.graph.get_mem i, by simp [source]⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl
  · exact aux _ hl.le
  · exact aux _ hl

end Plan

/-- `lem:distance` Core distances survive subdivision, even with zero weights. -/
theorem Proof.subdivision_distance (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (w : Fin m → ℝ≥0) (x y : ℕ) (hx : x < base) (hy : y < base) (c : ℝ≥0) :
    IsDistance (refined G base orders) w x y c ↔ IsDistance G w x y c := by
  exact (Plan.mk G base orders hbase ho).order_distance hx hy

/-- `lem:cut` Deleting a label has the same effect on reachability among old vertices. -/
theorem Proof.subdivision_cut (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (s : Fin m) (x y : ℕ) (hx : x < base) (hy : y < base) :
    Reach (without (refined G base orders) s) x y ↔ Reach (without G s) x y := by
  let P := Plan.mk G base orders hbase ho
  rw [cut_zero, cut_zero]
  constructor
  · intro r
    obtain ⟨c, p, h⟩ := P.project hx hy r
    exact (le_antisymm h zero_le) ▸ p
  · exact P.lift

/-- `lem:attach` Each vertex still reaches an old vertex after deleting a label. -/
theorem Proof.subdivision_attach (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (s : Fin m) (v : ℕ) (h : v ∈ vertices (refined G base orders)) :
    ∃ u, u ∈ vertices G ∧ u < base ∧ Reach (without (refined G base orders) s) v u := by
  exact (Plan.mk G base orders hbase ho).attach s h

end

end CoopSplitRefinement
