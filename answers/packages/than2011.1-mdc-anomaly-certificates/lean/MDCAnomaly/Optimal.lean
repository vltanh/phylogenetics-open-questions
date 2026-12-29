module

public import MDCAnomaly.Minimum
public import MDCAnomaly.Linear

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

private theorem not_equal (a b : Tree) (hv : valid (fork a b)) : taxa a ≠ taxa b := by
  intro h
  obtain ⟨i, hi⟩ := taxa_nonempty a
  exact Finset.disjoint_left.mp hv.2.2 hi (h ▸ hi)

private theorem mask_same (x y : Tree) (hx : valid x) (hy : valid y) (h : taxa x = taxa y) :
    mask x = mask y := by rw [← code_taxa _ hx, ← code_taxa _ hy, h]

private theorem optimal_children (strict : Bool) (w : ℕ → ℝ) (a b : Tree)
    (hv : valid (fork a b)) (ho : optimal strict w (fork a b)) :
    optimal strict w a ∧ optimal strict w b := by
  have hne := not_equal a b hv
  constructor
  · intro x hx tx
    have vx : valid (fork x b) := ⟨hx, hv.2.1, tx.symm ▸ hv.2.2⟩
    have ex : taxa (fork x b) = taxa (fork a b) := by rw [taxa, taxa, tx]
    obtain ⟨hl, he⟩ := ho _ vx ex
    rw [score, score, mask_same _ _ vx hv ex] at hl
    refine ⟨by linarith, ?_⟩
    intro hb h
    have hm := he hb (by rw [score, score, mask_same _ _ vx hv ex, h])
    rw [sameTopology] at hm
    exact (hm.resolve_right (fun e => hne e.1)).2.1
  · intro y hy ty
    have vy : valid (fork a y) := ⟨hv.1, hy, ty.symm ▸ hv.2.2⟩
    have ey : taxa (fork a y) = taxa (fork a b) := by rw [taxa, taxa, ty]
    obtain ⟨hl, he⟩ := ho _ vy ey
    rw [score, score, mask_same _ _ vy hv ey] at hl
    refine ⟨by linarith, ?_⟩
    intro hb h
    have hm := he hb (by rw [score, score, mask_same _ _ vy hv ey, h])
    rw [sameTopology] at hm
    exact (hm.resolve_right (fun e => hne (e.1.trans ty))).2.2

private theorem child_match (strict : Bool) (w : ℕ → ℝ) (a b x y : Tree)
    (ha : optimal strict w a) (hb : optimal strict w b)
    (hx : valid x) (hy : valid y)
    (hs : strict = true) (he : score w x + score w y = score w a + score w b)
    (tx : taxa x = taxa a) (ty : taxa y = taxa b) :
    sameTopology a x ∧ sameTopology b y := by
  obtain ⟨ea, ha'⟩ := ha x hx tx
  obtain ⟨eb, hb'⟩ := hb y hy ty
  exact ⟨ha' hs (by linarith), hb' hs (by linarith)⟩

theorem tests_iff (strict : Bool) (w : ℕ → ℝ) (t : Tree) (ht : valid t)
    (n : ℕ) (hn : (taxa t).card ≤ n) :
    tests strict w n t ↔ optimal strict w t := by
  induction t generalizing n with
  | leaf i =>
    rw [tests, true_iff]
    intro u hu tu
    cases u with
    | leaf j =>
      simp only [taxa, Finset.singleton_inj] at tu
      simp [score, sameTopology, tu]
    | fork x y =>
      have hs := (fork_sizes x y hu).1
      rw [tu, taxa, Finset.card_singleton] at hs
      have he := Finset.card_pos.mpr (taxa_nonempty x)
      omega
  | fork a b ih jh =>
    obtain ⟨sa, sb⟩ := fork_sizes a b ht
    rw [tests, ih ht.1 (n-1) (by omega), jh ht.2.1 (n-1) (by omega)]
    constructor
    · rintro ⟨ha, hb, hc⟩ u hu tu
      cases u with
      | leaf i =>
        rw [← tu, taxa, Finset.card_singleton] at sa
        have he := Finset.card_pos.mpr (taxa_nonempty a)
        omega
      | fork x y =>
        obtain ⟨hy, eq⟩ := fork_cut x y hu
        obtain ⟨sx, sy⟩ := fork_sizes x y hu
        have hm := mask_same _ _ hu ht tu
        rw [tu] at hy eq sx sy
        have lx := best_lower w x hu.1 (n-1) (by omega)
        have ly := best_lower w y hu.2.1 (n-1) (by omega)
        have hi := hc _ hy
        rw [eq] at hi
        obtain ⟨hi, hj⟩ := hi
        rw [score, score, hm]
        refine ⟨by linarith, ?_⟩
        intro hs h
        have hh : score w x + score w y = score w a + score w b := by linarith
        rw [sameTopology]
        rcases hj hs (by linarith) with he | he
        · rw [he, (fork_cut a b ht).2] at eq
          exact Or.inl ⟨he.symm, child_match _ _ a b x y ha hb hu.1 hu.2.1 hs hh he eq.symm⟩
        · rw [he, taxa, Finset.union_sdiff_cancel_right ht.2.2] at eq
          exact Or.inr ⟨eq, child_match _ _ a b y x ha hb hu.2.1 hu.1 hs
            (by rw [add_comm, hh]) eq.symm he⟩
    · intro ho
      obtain ⟨ha, hb⟩ := optimal_children _ _ _ _ ht ho
      refine ⟨ha, hb, ?_⟩
      intro Y hY
      obtain ⟨hy, hny⟩ := (cut_iff _ _).mp hY
      have dy := Finset.card_lt_card hy
      have dc := Finset.card_lt_card (Finset.sdiff_ssubset hy.1 hny)
      obtain ⟨x, vx, tx, ex⟩ := best_attained w (n-1) Y hny (by omega)
      obtain ⟨y, vy, ty, ey⟩ := best_attained w (n-1) _ (Finset.sdiff_nonempty.mpr hy.2)
        (by omega)
      have tv : valid (fork x y) := ⟨vx, vy, by rw [tx, ty]; exact Finset.disjoint_sdiff⟩
      have et : taxa (fork x y) = taxa (fork a b) := by
        rw [taxa, tx, ty, Finset.union_sdiff_of_subset hy.1]
      obtain ⟨hl, he⟩ := ho _ tv et
      rw [score, score, mask_same _ _ tv ht et, ex, ey] at hl he
      dsimp only
      refine ⟨by linarith, ?_⟩
      intro hs heq
      have hm := he hs (by rw [heq])
      rw [sameTopology] at hm
      rcases hm with hm | hm
      · exact Or.inl (tx.symm.trans hm.1.symm)
      · have e := Finset.union_sdiff_cancel_right tv.2.2
        rw [← taxa, et, ← hm.1, (fork_cut a b ht).2] at e
        exact Or.inr (e.trans tx).symm

theorem anomaly_test (strict : Bool) (q : ℕ → ℝ) (s : Tree) (hs : valid s) :
    survives strict q s ↔ tests strict (cladeWeight q s) (taxa s).card s := by
  rw [tests_iff _ _ _ hs _ le_rfl]
  simp only [survives, optimal, expected_score]

theorem anomaly_iff (q : ℕ → ℝ) (s : Tree) :
    (∃ t, valid t ∧ taxa t = taxa s ∧ expected q s t < expected q s s) ↔
    best (cladeWeight q s) (taxa s).card (taxa s) < expected q s s := by
  constructor
  · rintro ⟨t, ht, te, hl⟩
    rw [expected_score q s t] at hl
    have hb := best_lower (cladeWeight q s) t ht (taxa s).card (by rw [te])
    rw [te] at hb
    exact lt_of_le_of_lt hb hl
  · intro h
    obtain ⟨t, ht, te, he⟩ := best_attained (cladeWeight q s) (taxa s).card
      (taxa s) (taxa_nonempty s) le_rfl
    exact ⟨t, ht, te, by rw [expected_score q s t, he]; exact h⟩

end MDCAnomaly
