module

public import MDCAnomaly.Defs

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

theorem taxa_nonempty (t : Tree) : (taxa t).Nonempty := by
  induction t with
  | leaf i => exact ⟨i, by simp [taxa]⟩
  | fork a b ih _ => exact ih.mono Finset.subset_union_left

theorem code_taxa (t : Tree) (ht : valid t) : code (taxa t) = mask t := by
  induction t with
  | leaf i => simp [code, taxa, mask]
  | fork a b ih jh =>
    obtain ⟨ha, hb, hd⟩ := ht
    rw [mask, ← ih ha, ← jh hb, taxa]
    have e := Finset.fold_union_inter (op := fun x y : ℕ => x ||| y) (b₁ := 0) (b₂ := 0)
      (f := fun i => 2 ^ i) (s₁ := taxa a) (s₂ := taxa b)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at e
    simpa [code] using e

theorem cut_iff (A B : Cluster) :
    B ∈ cuts A ↔ B ⊂ A ∧ B.Nonempty := by
  simp only [cuts, Finset.mem_filter, Finset.mem_powerset,
    Finset.ssubset_iff_subset_ne, Finset.ne_empty_iff_nonempty, and_assoc, and_left_comm,
    and_comm]

theorem fork_sizes (a b : Tree) (h : valid (fork a b)) :
    (taxa a).card < (taxa (fork a b)).card ∧
    (taxa b).card < (taxa (fork a b)).card := by
  rw [taxa, Finset.card_union_of_disjoint h.2.2]
  have ha := Finset.card_pos.mpr (taxa_nonempty a)
  have hb := Finset.card_pos.mpr (taxa_nonempty b)
  omega

theorem fork_cut (a b : Tree) (h : valid (fork a b)) :
    taxa a ∈ cuts (taxa (fork a b)) ∧ taxa (fork a b) \ taxa a = taxa b := by
  refine ⟨(cut_iff _ _).mpr ⟨?_, taxa_nonempty a⟩,
    Finset.union_sdiff_cancel_left h.2.2⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
    fun e => (fork_sizes a b h).1.ne (congrArg Finset.card e)⟩

private theorem singleton_no_cut (i : ℕ) : ¬ (cuts {i}).Nonempty := by
  rintro ⟨B, hb⟩
  obtain ⟨h, e⟩ := (cut_iff _ _).mp hb
  have h1 := Finset.card_lt_card h
  rw [Finset.card_singleton] at h1
  have h2 := Finset.card_pos.mpr e
  omega

theorem best_lower (w : ℕ → ℝ) (t : Tree) (ht : valid t)
    (n : ℕ) (hn : (taxa t).card ≤ n) :
    best w n (taxa t) ≤ score w t := by
  induction t generalizing n with
  | leaf i =>
    cases n <;> simp [best, taxa, score, singleton_no_cut]
  | fork a b ih jh =>
    obtain ⟨ha, hb⟩ := fork_sizes a b ht
    obtain ⟨h, e⟩ := fork_cut a b ht
    have hc : (cuts (taxa (fork a b))).Nonempty := ⟨taxa a, h⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [best, dite_eq_left hc, score, code_taxa _ ht]
      apply add_le_add_right
      apply le_trans (Finset.inf'_le _ h)
      rw [e]
      exact add_le_add (ih ht.1 n (by omega)) (jh ht.2.1 n (by omega))

theorem best_attained (w : ℕ → ℝ) (n : ℕ) (A : Cluster)
    (ha : A.Nonempty) (hn : A.card ≤ n) :
    ∃ t, valid t ∧ taxa t = A ∧ score w t = best w n A := by
  have hp := Finset.card_pos.mpr ha
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    by_cases hc : (cuts A).Nonempty
    · rw [best, dite_eq_left hc]
      obtain ⟨B, hb, hmin⟩ := Finset.exists_mem_eq_inf' hc
        (fun B => best w n B + best w n (A \ B))
      obtain ⟨hs, hv⟩ := (cut_iff _ _).mp hb
      have hk := Finset.card_lt_card hs
      have hd := Finset.card_lt_card (Finset.sdiff_ssubset hs.1 hv)
      have hf := Finset.sdiff_nonempty.mpr hs.2
      obtain ⟨x, vx, tx, ex⟩ := ih B hv (by omega) (Finset.card_pos.mpr hv)
      obtain ⟨y, vy, ty, ey⟩ := ih (A \ B) hf (by omega) (Finset.card_pos.mpr hf)
      have vt : valid (fork x y) := by
        exact ⟨vx, vy, by rw [tx, ty]; exact Finset.disjoint_sdiff⟩
      have tt : taxa (fork x y) = A := by rw [taxa, tx, ty, Finset.union_sdiff_of_subset hs.1]
      refine ⟨fork x y, vt, tt, ?_⟩
      rw [score, ← code_taxa _ vt, tt, ex, ey, hmin]
    · obtain ⟨i, hi⟩ := ha
      have e : {i} = A := by
        by_contra h
        exact hc ⟨{i}, (cut_iff _ _).mpr ⟨Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr hi, h⟩, Finset.singleton_nonempty _⟩⟩
      exact ⟨leaf i, trivial, e, by rw [score, best, dite_eq_right hc]⟩

end MDCAnomaly
