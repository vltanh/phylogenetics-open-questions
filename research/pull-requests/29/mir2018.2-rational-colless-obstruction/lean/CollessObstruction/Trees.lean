import CollessObstruction.Collision

namespace CollessObstruction

theorem iso_refl (T : Tree) : Iso T T := by
  induction T with
  | node n c ih => exact Iso.node (Equiv.refl _) (fun i => ih i)

theorem iso_arity {m n : ℕ} {c : Fin m → Tree} {d : Fin n → Tree}
    (h : Iso (.node m c) (.node n d)) : m = n := by
  cases h with
  | node e _ => simpa using Fintype.card_congr e

theorem regular_valid {w : List ℕ} (hw : Allowed w) : Valid (regular w) := by
  revert hw
  induction w with
  | nil => simp [regular, leaf, Valid]
  | cons d w ih =>
      intro hw
      exact ⟨Or.inr (allowed_head_ge_two hw), fun _ => ih (allowed_tail hw)⟩

theorem regular_degree_four {w : List ℕ} (hw : Allowed w) : DegreeFour (regular w) := by
  revert hw
  induction w with
  | nil => simp [regular, leaf, DegreeFour]
  | cons d w ih =>
      intro hw
      have hd : d ≤ 4 := by
        rcases hw d (by simp) with rfl | rfl | rfl <;> decide
      exact ⟨hd, fun _ => ih (allowed_tail hw)⟩

theorem regular_symmetric (w : List ℕ) : FullySymmetric (regular w) := by
  induction w with
  | nil => simp [regular, leaf, FullySymmetric]
  | cons d w ih => exact ⟨fun _ => ih, fun _ _ => iso_refl (regular w)⟩

/-- Equality of ordered degree words is forced even by unordered tree isomorphism. -/
theorem regular_iso_injective {u v : List ℕ} (hu : Allowed u) (hv : Allowed v)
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
          exact List.cons.injEq.mpr
            ⟨hde, ih (allowed_tail hu) (allowed_tail hv) htail⟩

theorem regular_leaves {w : List ℕ} (hw : Allowed w) : leaves (regular w) = w.prod := by
  revert hw
  induction w with
  | nil => simp [regular, leaf, leaves]
  | cons d w ih =>
      intro hw
      have ht := ih (allowed_tail hw)
      have hd : d ≠ 0 := by have := allowed_head_ge_two hw; omega
      simp [regular, leaves, hd, ht, nsmul_eq_mul]

theorem regular_fsize (f : ℕ → ℝ) (w : List ℕ) :
    fsize f (regular w) = realWordWeight f w := by
  induction w with
  | nil => simp [regular, leaf, fsize, realWordWeight]
  | cons d w ih => simp [regular, fsize, realWordWeight, ih, nsmul_eq_mul]

theorem regular_index_zero (D : Dissimilarity) (f : ℕ → ℝ)
    (hD : ZeroOnConstants D) (w : List ℕ) : index D f (regular w) = 0 := by
  induction w with
  | nil => simp [regular, leaf, index]
  | cons d w ih =>
      simp [regular, index, ih, hD d (fsize f (regular w))]

theorem join_valid {T U : Tree} (hT : Valid T) (hU : Valid U) : Valid (join T U) := by
  refine ⟨Or.inr (by decide), ?_⟩
  intro i
  change Valid (if i = 0 then T else U)
  split_ifs <;> assumption

theorem join_degree_four {T U : Tree} (hT : DegreeFour T) (hU : DegreeFour U) :
    DegreeFour (join T U) := by
  refine ⟨by decide, ?_⟩
  intro i
  change DegreeFour (if i = 0 then T else U)
  split_ifs <;> assumption

theorem join_not_symmetric {T U : Tree} (h : ¬Iso T U) :
    ¬FullySymmetric (join T U) := by
  intro hs
  have ht := hs.2 (0 : Fin 2) (1 : Fin 2)
  exact h (by simpa [join] using ht)

theorem join_leaves (T U : Tree) : leaves (join T U) = leaves T + leaves U := by
  simp [join, leaves, Fin.sum_univ_two]

theorem join_index_zero (D : Dissimilarity) (f : ℕ → ℝ) (hD : ZeroOnConstants D)
    {T U : Tree} (hsize : fsize f T = fsize f U)
    (hT : index D f T = 0) (hU : index D f U = 0) : index D f (join T U) = 0 := by
  have hvalues : (fun i : Fin 2 => fsize f (if i = 0 then T else U)) =
      fun _ => fsize f T := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, hsize]
  have hindices : (fun i : Fin 2 => index D f (if i = 0 then T else U)) =
      fun _ => (0 : ℝ) := by
    funext i
    by_cases hi : i = 0 <;> simp [hi, hT, hU]
  change D 2 (fun i : Fin 2 => fsize f (if i = 0 then T else U)) +
    ∑ i : Fin 2, index D f (if i = 0 then T else U) = 0
  rw [hvalues, hindices, hD]
  simp

/-- At a fixed leaf count, the leaf weight and the degree-minus-one weight cancel. -/
theorem affine_word_identity (f : ℕ → ℝ) (g : ℕ → ℕ) (b c : ℝ)
    (hg : g 0 = 0)
    (hfg : ∀ k, (k = 2 ∨ k = 3 ∨ k = 4) →
      f k = b * ((k : ℝ) - 1) + c * g k)
    {w : List ℕ} (hw : Allowed w) :
    realWordWeight f w + b = (f 0 + b) * w.prod + c * wordWeight g w := by
  revert hw
  induction w with
  | nil => simp [realWordWeight, wordWeight, hg]
  | cons d w ih =>
      intro hw
      have ht := ih (allowed_tail hw)
      have hmult := congrArg (fun x : ℝ => (d : ℝ) * x) ht
      rw [realWordWeight, wordWeight, List.prod_cons, hfg d (hw d (by simp))]
      push_cast
      dsimp at hmult
      nlinarith

theorem affine_word_collision (f : ℕ → ℝ) (hf : AffineCommensurable f) :
    ∃ u v : List ℕ, Allowed u ∧ Allowed v ∧ u ≠ v ∧
      u.prod = v.prod ∧ realWordWeight f u = realWordWeight f v := by
  obtain ⟨b, c, g, hg, hfg⟩ := hf
  obtain ⟨u, v, hu, hv, hne, hpu, hpv, hw⟩ := natural_word_collision g
  have hp : u.prod = v.prod := hpu.trans hpv.symm
  refine ⟨u, v, hu, hv, hne, hp, ?_⟩
  have hx := affine_word_identity f g b c hg hfg hu
  have hy := affine_word_identity f g b c hg hfg hv
  rw [hp, hw] at hx
  linarith

/-- Main source-model result, including the actual zero-index counterexample. -/
theorem affine_obstruction (D : Dissimilarity) (f : ℕ → ℝ)
    (hD : ZeroOnConstants D) (hf : AffineCommensurable f) :
    ∃ T U : Tree, Valid T ∧ Valid U ∧ DegreeFour T ∧ DegreeFour U ∧
      FullySymmetric T ∧ FullySymmetric U ∧ ¬Iso T U ∧
      leaves T = leaves U ∧ fsize f T = fsize f U ∧
      Valid (join T U) ∧ DegreeFour (join T U) ∧
      index D f (join T U) = 0 ∧ ¬FullySymmetric (join T U) := by
  obtain ⟨u, v, hu, hv, hne, hp, hw⟩ := affine_word_collision f hf
  have hni : ¬Iso (regular u) (regular v) := by
    intro he
    exact hne (regular_iso_injective hu hv he)
  have hs : fsize f (regular u) = fsize f (regular v) := by
    simpa only [regular_fsize] using hw
  exact ⟨regular u, regular v, regular_valid hu, regular_valid hv,
    regular_degree_four hu, regular_degree_four hv, regular_symmetric u,
    regular_symmetric v, hni, by simpa only [regular_leaves hu, regular_leaves hv] using hp,
    hs, join_valid (regular_valid hu) (regular_valid hv),
    join_degree_four (regular_degree_four hu) (regular_degree_four hv),
    join_index_zero D f hD hs (regular_index_zero D f hD u) (regular_index_zero D f hD v),
    join_not_symmetric hni⟩

theorem affine_not_sound (D : Dissimilarity) (f : ℕ → ℝ)
    (hD : ZeroOnConstants D) (hf : AffineCommensurable f) : ¬Sound D f := by
  obtain ⟨T, U, _, _, _, _, _, _, _, _, _, hv, _, hz, hn⟩ :=
    affine_obstruction D f hD hf
  intro hs
  exact hn ((hs (join T U) hv).mp hz)

theorem natural_not_sound (D : Dissimilarity) (f : ℕ → ℕ)
    (hD : ZeroOnConstants D) : ¬Sound D (fun k => (f k : ℝ)) := by
  apply affine_not_sound D _ hD
  refine ⟨0, 1, (fun k => if k = 0 then 0 else f k), by simp, ?_⟩
  intro k hk
  rcases hk with rfl | rfl | rfl <;> simp

end CollessObstruction
