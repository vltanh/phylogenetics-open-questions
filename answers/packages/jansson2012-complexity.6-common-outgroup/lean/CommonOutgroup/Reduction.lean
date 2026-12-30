module

public import CommonOutgroup.Budget

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V C : Type*} {a r q : ℕ}

theorem excludes_empty : Excludes (∅ : Finset (Triple (Parts V C a r))) := by
  intro j i b d
  simp

theorem excludes_demands [Fintype V] [Fintype C] (G : Graph V C) (a r : ℕ) :
    Excludes (demands G a r) := by
  exact anchor_extra G

theorem forced_iff [Fintype V] {R : Finset (Triple V)}
    {H : Hierarchy V} (hh : IsTree H) :
    forced R ⊆ shown H ↔ R ⊆ shown H := by
  classical
  constructor
  · exact fun h _ ht => h (mem_filter.mpr ⟨mem_univ _, fun _ _ hf => hf ht⟩)
  · exact fun hf _ ht => (mem_filter.mp ht).2 H hh hf

variable [Fintype V] [Fintype C] {G : Graph V C}

theorem excludes_forced (ha : Avoidable G) (a r : ℕ) :
    Excludes (forced (demands G a r)) := by
  classical
  intro j i b d h
  obtain ⟨S, hs, hj⟩ := ha j
  obtain ⟨U, hU, hb, _, hi⟩ := (mem_shown.mp
    ((forced_iff (realize_tree G S a r)).mpr (realize_fits hs a r) h)).2
  exact hi (anchor_region hU hb (mem_image.mpr ⟨b,mem_univ _,rfl⟩) (mem_marker.mpr hj))

omit [Fintype V] [Fintype C] in
theorem scale_gap (v : ℕ) (hr : r = q * (v + 2)) (hq : 2 ≤ q)
    (ha : 2 ≤ a) : a * (a - 1) * (v + 2) < scale a r := by
  have h : v + 2 < r := by nlinarith
  exact Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (by omega) (by omega))

variable [DecidableEq (Triple (Parts V C a r))] {P : Finset (Triple (Parts V C a r))}

theorem threshold (G : Graph V C) (hP : Excludes P)
    (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a)
    (hr : r = q * (Fintype.card V + 2)) (hq : 2 ≤ q) (k : ℕ) :
    (∃ S, Separates G S ∧ cost G S ≤ k) ↔
      ∃ H : Tree V C a r, IsTree H ∧ demands G a r ⊆ shown H ∧
        (shown H \ P).card < scale a r * (k + 1) := by
  constructor
  · rintro ⟨S, hs, hk⟩
    refine ⟨realize G S a r, realize_tree _ _ _ _, realize_fits hs a r, ?_⟩
    have hb := (card_le_card (sdiff_subset (t := P))).trans (witness_upper G S ha)
    have hg := scale_gap (Fintype.card V) hr hq (a := a) (by omega)
    have hc := Nat.mul_le_mul_left (scale a r) hk
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rintro ⟨H, hh, hf, hk⟩
    exact ⟨extract G H, extract_separates (by omega) hf,
      Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left ((cut_lower hP hh hf).trans_lt hk))⟩

theorem transfer {H : Tree V C a r} {S : Finset (Option V)}
    (hP : Excludes P) (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a)
    (hr : r = q * (Fintype.card V + 2)) (hq : 2 ≤ q)
    (hh : IsTree H) (hf : demands G a r ⊆ shown H)
    (hs : Separates G S) (hpos : 0 < cost G S) (m d : ℕ)
    (happrox : ∀ K, IsTree K → demands G a r ⊆ shown K →
      d * (shown H \ P).card ≤ m * (shown K \ P).card) :
    Separates G (extract G H) ∧
      d * q * cost G (extract G H) ≤ m * (q + 1) * cost G S := by
  have hscale := scale_gap (Fintype.card V) hr hq (a := a) (by omega)
  refine ⟨extract_separates (by omega) hf, Nat.le_of_mul_le_mul_left ?_
    (show 0 < scale a r by omega)⟩
  have hup := (card_le_card (sdiff_subset (t := P))).trans (witness_upper G S ha)
  have hslack : q * (a * (a - 1) * (Fintype.card V + 2)) ≤ scale a r * cost G S := by
    calc
      _ = scale a r := by unfold scale; rw [hr]; ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ hpos
  calc
    _ = q * (d * (scale a r * cost G (extract G H))) := by ring
    _ ≤ q * (m * (a * (a - 1) * (Fintype.card V + 2) + scale a r * cost G S)) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (cut_lower hP hh hf)).trans
        ((happrox _ (realize_tree G S a r) (realize_fits hs a r)).trans
          (Nat.mul_le_mul_left _ hup)))
    _ = m * (q * (a * (a - 1) * (Fintype.card V + 2)) + q * (scale a r * cost G S)) := by ring
    _ ≤ m * (scale a r * cost G S + q * (scale a r * cost G S)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hslack _)
    _ = _ := by ring

end

end CommonOutgroup
