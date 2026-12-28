module

public import CollessWeights.Profile

@[expose] public section
namespace CollessWeights
open scoped BigOperators

theorem allowed_tail {d : ℕ} {w : List ℕ} (h : allowed (d::w)) : allowed w :=
  fun a ha => h a (by simp [ha])

theorem allowed_head_ge_two {d : ℕ} {w : List ℕ} (h : allowed (d::w)) : 2 ≤ d :=
  h d (by simp)

theorem iso_refl (T : Tree) : Iso T T := by
  induction T with
  | node n c ih => exact Iso.node (Equiv.refl _) (fun i => ih i)

theorem iso_arity {m n : ℕ} {c : Fin m → Tree} {d : Fin n → Tree}
    (h : Iso (.node m c) (.node n d)) : m = n := by
  cases h with
  | node e _ => simpa using Fintype.card_congr e

theorem regular_valid {w : List ℕ} (hw : allowed w) : Valid (regular w) := by
  revert hw
  induction w with
  | nil => simp [regular, Valid]
  | cons d w ih =>
      intro hw
      exact ⟨Or.inr (allowed_head_ge_two hw), fun _ => ih (allowed_tail hw)⟩

theorem regular_symmetric (w : List ℕ) : FullySymmetric (regular w) := by
  induction w with
  | nil => simp [regular, FullySymmetric]
  | cons d w ih => exact ⟨fun _ => ih, fun _ _ => iso_refl (regular w)⟩

/-- Equality of ordered degree words is forced even by unordered tree isomorphism. -/
theorem regular_iso_injective {u v : List ℕ} (hu : allowed u) (hv : allowed v)
    (he : Iso (regular u) (regular v)) : u = v := by
  revert hu hv he
  induction u generalizing v with
  | nil =>
      intro hu hv he
      cases v with
      | nil => rfl
      | cons d v =>
          have hd := allowed_head_ge_two hv
          have hz : 0 = d := iso_arity he
          omega
  | cons d u ih =>
      intro hu hv he
      cases v with
      | nil =>
          have hd := allowed_head_ge_two hu
          have hz : d = 0 := iso_arity he
          omega
      | cons e v =>
          have hde : d = e := iso_arity he
          have hd := allowed_head_ge_two hu
          have htail : Iso (regular u) (regular v) := by
            cases he with
            | node p h => exact h ⟨0, by omega⟩
          rw [hde, ih (allowed_tail hu) (allowed_tail hv) htail]

theorem regular_leaves {w : List ℕ} (hw : allowed w) : leaves (regular w) = w.prod := by
  revert hw
  induction w with
  | nil => simp [regular, leaves]
  | cons d w ih =>
      intro hw
      have ht := ih (allowed_tail hw)
      have hd : d ≠ 0 := by have := allowed_head_ge_two hw; omega
      simp [regular, leaves, hd, ht, nsmul_eq_mul]

theorem iso_symm {T U : Tree} (h : Iso T U) : Iso U T := by
  induction h with
  | node e _ ih =>
      apply Iso.node e.symm
      intro i
      simpa using ih (e.symm i)

theorem iso_trans {T U V : Tree} (h : Iso T U) (hv : Iso U V) : Iso T V := by
  induction h generalizing V with
  | node e _ ih =>
      cases hv with
      | node e' he' =>
          apply Iso.node (e.trans e')
          exact fun i => ih i (he' (e i))

theorem iso_fsize (f : ℕ → ℝ) {T U : Tree} (h : Iso T U) :
    fsize f T = fsize f U := by
  induction h with
  | node e he ih =>
      have hsize := iso_arity (Iso.node e he)
      subst hsize
      simp only [fsize]
      congr 1
      exact Fintype.sum_equiv e _ _ ih

theorem symmetric_word (T : Tree) (hT : Valid T) (hS : FullySymmetric T) :
    ∃ w, allowed w ∧ Iso T (regular w) := by
  induction T with
  | node d c ih =>
      rcases hT.1 with hd | hd
      · subst d
        refine ⟨[], by simp [allowed], ?_⟩
        apply Iso.node (Equiv.refl _)
        intro i
        exact Fin.elim0 i
      · let j : Fin d := ⟨0, by omega⟩
        obtain ⟨w, hw, hiso⟩ := ih j (hT.2 j) (hS.1 j)
        refine ⟨d::w, ?_, Iso.node (Equiv.refl _) ?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact hd
          · exact hw k hk
        · intro i
          exact iso_trans (hS.2 i j) hiso

theorem index_nonneg (D : Dissimilarity) (hD : Faithful D) (f : ℕ → ℝ) (T : Tree) :
    0 ≤ index D f T := by
  induction T with
  | node n c ih =>
      rw [index]
      split
      · rfl
      · rename_i hn
        exact add_nonneg (hD n (by omega) _).1
          (Finset.sum_nonneg fun i _ => ih i)

theorem symmetric_index_zero (D : Dissimilarity) (hD : Faithful D)
    (f : ℕ → ℝ) (T : Tree) (h : FullySymmetric T) : index D f T = 0 := by
  induction T with
  | node n c ih =>
      rw [index]
      split
      · rfl
      · rename_i hn
        have hd := (hD n (by omega) (fun i => fsize f (c i))).2.1.mpr
          (fun i j => iso_fsize f (h.2 i j))
        simp [hd, fun i => ih i (h.1 i)]

theorem hyperplane_criterion (D : Dissimilarity) (hD : Faithful D) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) : Sound D f ↔ ∀ u v, allowed u → allowed v →
      u ≠ v → profileSize f u ≠ profileSize f v := by
  constructor
  · intro sound u v hu hv hne hsize
    have hsize' : fsize f (regular u) = fsize f (regular v) := by
      rw [adjusted_size f u hu, adjusted_size f v hv, hsize]
    let children : Fin 2 → Tree := fun i => if i = 0 then regular u else regular v
    have hJoin : Valid (.node 2 children) := by
      refine ⟨Or.inr (by decide), ?_⟩
      intro i
      change Valid (if i = 0 then regular u else regular v)
      split
      · exact regular_valid hu
      · exact regular_valid hv
    have hz : index D f (.node 2 children) = 0 := by
      have hconst : ∀ i, fsize f (children i) = fsize f (regular u) := by
        intro i
        by_cases hi : i = 0 <;> simp [children, hi, hsize']
      have hsum : ∀ i, index D f (children i) = 0 := by
        intro i
        by_cases hi : i = 0 <;>
          simp [children, hi, symmetric_index_zero D hD f, regular_symmetric]
      have hd := (hD 2 (by decide) (fun i => fsize f (children i))).2.1.mpr
        (fun i j => (hconst i).trans (hconst j).symm)
      simp [index, hd, hsum]
    have hiso := ((sound _ hJoin).mp hz).2 (0 : Fin 2) (1 : Fin 2)
    exact hne (regular_iso_injective hu hv (by simpa [children] using hiso))
  · intro inj T hT
    refine ⟨?_, symmetric_index_zero D hD f T⟩
    intro hz
    induction T with
    | node n c ih =>
        rw [index] at hz
        by_cases hn : n = 0
        · subst n
          exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
        · rw [if_neg hn] at hz
          have hDn := hD n (by omega) (fun i => fsize f (c i))
          have hnon (i : Fin n) := index_nonneg D hD f (c i)
          have hsum : 0 ≤ ∑ i, index D f (c i) := Finset.sum_nonneg (fun i _ => hnon i)
          have hd : D n (fun i => fsize f (c i)) = 0 := by linarith [hDn.1]
          have hzero : ∀ i, index D f (c i) = 0 := by
            intro i
            have hb := Finset.single_le_sum (f := fun j => index D f (c j))
              (fun j _ => hnon j) (Finset.mem_univ i)
            linarith [hnon i]
          have hchildren : ∀ i, FullySymmetric (c i) := fun i => ih i (hT.2 i) (hzero i)
          refine ⟨hchildren, fun i j => ?_⟩
          obtain ⟨u, hu, hi⟩ := symmetric_word _ (hT.2 i) (hchildren i)
          obtain ⟨v, hv, hj⟩ := symmetric_word _ (hT.2 j) (hchildren j)
          have hsize := hDn.2.1.mp hd i j
          rw [iso_fsize f hi, iso_fsize f hj, adjusted_size f u hu, adjusted_size f v hv] at hsize
          have he : u = v := by by_contra h; exact inj u v hu hv h hsize
          subst v
          exact iso_trans hi (iso_symm hj)

end CollessWeights
