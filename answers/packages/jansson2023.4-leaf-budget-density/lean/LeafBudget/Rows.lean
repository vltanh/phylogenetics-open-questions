module

public import LeafBudget.Glue

@[expose] public section
namespace LeafBudget
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset

variable {U V S A B C X Y : Labels} {H K G : Family}

variable {n : ℕ} {q : ℚ} {f g : Objective}

theorem full_self (h : Full S H) : trace H S = H := by
  ext A
  constructor
  · intro ha
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
    rw [inter_eq_left.mpr (h.sub X hx)]
    exact hx
  · intro ha
    exact mem_image.mpr ⟨A, ha, inter_eq_left.mpr (h.sub A ha)⟩

theorem bag_value :
    Row U U f A G n q ↔ A ⊆ U ∧ Full A G ∧ A.card = n ∧ q ≤ f A G := by
  constructor
  · rintro ⟨S, hs, H, h, rfl, rfl, e, le⟩
    rw [inter_eq_left.mpr hs, full_self h]
    exact ⟨hs, h, e, le⟩
  · rintro ⟨hs, h, e, le⟩
    exact ⟨_, hs, _, h, inter_eq_left.mpr hs, full_self h, e, le⟩

theorem forget (a : C ⊆ B) :
    Row U C f A G n q ↔
      ∃ D K, Row U B f D K n q ∧ D ∩ C = A ∧ trace K A = G := by
  constructor
  · rintro ⟨S, hs, H, h, rfl, rfl, e, le⟩
    refine ⟨_, _, ⟨_, hs, _, h, rfl, rfl, e, le⟩, ?_, trace_twice _ (inter_subset_inter Subset.rfl a)⟩
    rw [inter_assoc, inter_eq_right.mpr a]
  · rintro ⟨D, K, ⟨S, hs, H, h, rfl, rfl, e, le⟩, rfl, rfl⟩
    exact ⟨_, hs, _, h, by rw [inter_assoc, inter_eq_right.mpr a],
      (trace_twice H inter_subset_left).symm, e, le⟩

theorem join_result (d : U ∩ V ⊆ B) (b : B ⊆ V) (su : S ⊆ U ∪ V)
    (sa : S ∩ B = A) (hg : trace H A = G) :
    (S ∩ U) ∪ (S ∩ V) = S ∧ (S ∩ U) ∩ (S ∩ V) = A ∩ (U ∩ V) ∧
    (S ∩ U) ∩ (U ∩ V) = A ∩ (U ∩ V) ∧ (S ∩ V) ∩ B = A ∧
    trace (trace H (S ∩ U)) (A ∩ (U ∩ V)) = trace G (A ∩ (U ∩ V)) ∧
    trace (trace H (S ∩ V)) A = G := by
  subst A G
  refine ⟨(inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr su), ?_, ?_, ?_, ?_, ?_⟩
  · rw [inter_assoc S B, inter_eq_right.mpr d]
    ext x
    simp only [mem_inter]
    tauto
  · rw [inter_assoc S B, inter_eq_right.mpr d, inter_assoc,
      inter_eq_right.mpr inter_subset_left]
  · rw [inter_assoc, inter_eq_right.mpr b]
  · rw [trace_twice _ (show (S ∩ B) ∩ (U ∩ V) ⊆ S ∩ U from
      inter_subset_inter inter_subset_left inter_subset_left), trace_twice _ inter_subset_left]
  · exact trace_twice _ (inter_subset_inter Subset.rfl b)

theorem join_domains (d : U ∩ V ⊆ B) (b : B ⊆ V)
    (x : X ⊆ U) (y : Y ⊆ V) (e : X ∩ (U ∩ V) = A ∩ (U ∩ V)) (a : Y ∩ B = A) :
    X ∩ Y = A ∩ (U ∩ V) ∧ (X ∪ Y) ∩ U = X ∧ (X ∪ Y) ∩ V = Y ∧ (X ∪ Y) ∩ B = A := by
  have m : Y ∩ (U ∩ V) = A ∩ (U ∩ V) := by
    rw [← a, inter_assoc, inter_eq_right.mpr d]
  have l (z : ℕ) (hz : z ∈ X) (hv : z ∈ V) : z ∈ Y := by
    have t : z ∈ X ∩ (U ∩ V) := mem_inter.mpr ⟨hz, mem_inter.mpr ⟨x hz, hv⟩⟩
    rw [e, ← m] at t
    exact (mem_inter.mp t).1
  have r (z : ℕ) (hz : z ∈ Y) (hu : z ∈ U) : z ∈ X := by
    have t : z ∈ Y ∩ (U ∩ V) := mem_inter.mpr ⟨hz, mem_inter.mpr ⟨hu, y hz⟩⟩
    rw [m, ← e] at t
    exact (mem_inter.mp t).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e]
    ext z
    simp only [mem_inter]
    exact ⟨fun ⟨hx, hy⟩ => ⟨hx, x hx, y hy⟩, fun ⟨hx, _, hv⟩ => ⟨hx, l z hx hv⟩⟩
  · ext z
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨h, u⟩ => h.elim id (fun hz => r z hz u), fun z => ⟨Or.inl z, x z⟩⟩
  · ext z
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨h, v⟩ => h.elim (fun hz => l z hz v) id, fun z => ⟨Or.inr z, y z⟩⟩
  · rw [← a]
    ext z
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨h, v⟩ => ⟨h.elim (fun hz => l z hz (b v)) id, v⟩,
      fun ⟨z, v⟩ => ⟨Or.inr z, v⟩⟩

theorem join_iff (d : U ∩ V ⊆ B) (b : B ⊆ V) :
    Row (U ∪ V) B (combine U V f g) A G n q ↔
      ∃ i j l r, n + (A ∩ (U ∩ V)).card = i + j ∧ q ≤ l + r ∧
        Row U (U ∩ V) f (A ∩ (U ∩ V)) (trace G (A ∩ (U ∩ V))) i l ∧
        Row V B g A G j r := by
  constructor
  · rintro ⟨S, hs, H, h, sa, hg, rfl, le⟩
    obtain ⟨un, its, el, er, tl, tr⟩ := join_result d b hs sa hg
    refine ⟨_, _, _, _, ?_, le, ⟨_, inter_subset_right, _,
      full_trace h inter_subset_left, el, tl, rfl, le_rfl⟩,
      ⟨_, inter_subset_right, _, full_trace h inter_subset_left, er, tr, rfl, le_rfl⟩⟩
    have ec := card_union_add_card_inter (S ∩ U) (S ∩ V)
    rwa [un, its] at ec
  · rintro ⟨_, _, l, r, cnt, qq, ⟨X, x, L, left, e, hl, rfl, le⟩,
        ⟨Y, y, M, right, a, hr, rfl, re⟩⟩
    obtain ⟨eq, ul, ur, dom⟩ := join_domains d b x y e a
    have agree : trace L (X ∩ Y) = trace M (X ∩ Y) := by
      rw [eq, hl, ← hr, trace_twice _ inter_subset_left]
    obtain ⟨F, tree, fl, fr⟩ := amalgamate left right agree
    have ay : A ⊆ Y := a ▸ inter_subset_left
    refine ⟨_, union_subset_union x y, _, tree, dom, ?_, ?_, ?_⟩
    · rw [← trace_twice F ay, fr, hr]
    · have e := card_union_add_card_inter X Y
      rw [eq] at e
      exact Nat.add_right_cancel (e.trans cnt.symm)
    · rw [combine, ul, ur, fl, fr]
      exact qq.trans (add_le_add le re)

variable {ι : Type*} [DecidableEq ι] {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}

theorem trace_display (a : A ⊆ S) (u : Triplet) :
    Displays A (trace H A) u ↔ support u ⊆ A ∧ Displays S H u := by
  constructor
  · rintro ⟨hu, X, hx, l, r, o⟩
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨hu, hu.trans a, _, hy, (mem_inter.mp l).1, (mem_inter.mp r).1,
      fun h => o (mem_inter.mpr ⟨h, hu (by simp [support])⟩)⟩
  · rintro ⟨hu, _, X, hx, l, r, o⟩
    exact ⟨hu, _, mem_image_of_mem _ hx, mem_inter.mpr ⟨l, hu (by simp [support])⟩,
      mem_inter.mpr ⟨r, hu (by simp [support])⟩, fun h => o (mem_inter.mp h).1⟩

omit [DecidableEq ι] in
theorem local_score (hi : supported I t U) :
    score I t w (S ∩ U) (trace H (S ∩ U)) = score I t w S H := by
  unfold score
  apply sum_congr rfl
  intro i h
  have e : Displays (S ∩ U) (trace H (S ∩ U)) (t i) ↔ Displays S H (t i) := by
    rw [trace_display inter_subset_left]
    exact ⟨fun z => z.2, fun z => ⟨subset_inter z.1 (hi _ h), z⟩⟩
  simp only [e]

theorem score_union (hi : supported I t U) (hj : supported J t V) (d : Disjoint I J) :
    score (I ∪ J) t w = combine U V (score I t w) (score J t w) := by
  funext S H
  rw [combine, local_score hi, local_score hj]
  exact sum_union d

omit [DecidableEq ι] in
theorem erase_nil (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ) (S : Labels)
    (H : Family) : score I t w S (H.erase ∅) = score I t w S H := by
  unfold score
  apply sum_congr rfl
  intro i _
  have e : Displays S (H.erase ∅) (t i) ↔ Displays S H (t i) := by
    constructor
    · rintro ⟨a, C, hc, z⟩
      exact ⟨a, C, (mem_erase.mp hc).2, z⟩
    · rintro ⟨a, C, hc, l, z⟩
      exact ⟨a, C, mem_erase.mpr ⟨(show C.Nonempty from ⟨_, l⟩).ne_empty, hc⟩, l, z⟩
  simp only [e]

end
end LeafBudget
