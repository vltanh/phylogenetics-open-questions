module

public import RankedForests.Permutation

@[expose] public section
namespace RankedForests

private theorem all_congr_on {l : List ℕ} {p q : ℕ → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.all_cons, List.all_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem any_congr_on {l : List ℕ} {p q : ℕ → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.any_cons, List.any_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem exists_exchange (i : Fin 4) (s : Ranking) (hs : s ∈ rankings 5)
    (e : ℕ) (he : e < 3) (u : ℕ) (hu : u < 32) :
    (populations 5 (swapLabels i s) e).any (below (exchange i u)) =
    (populations 5 s e).any (below u) := by
  unfold populations
  rw [(lineage_permutation i s hs ⟨e+1,by omega⟩).any_eq, List.any_map]
  apply any_congr_on
  intro a ha
  exact exchange_below i ⟨u,hu⟩ ⟨a,(masks_bounded s hs).2 ⟨e+1,by omega⟩ a ha⟩

theorem exchange_state (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    stateOK 5 (swapLabels i s) (swapLabels i g) e j = stateOK 5 s g e j := by
  unfold stateOK
  rw [(lineage_permutation i g hg ⟨j,hj⟩).all_eq, List.all_map]
  apply all_congr_on
  intro u hu
  exact exists_exchange i s hs e he u ((masks_bounded g hg).2 ⟨j,hj⟩ u hu)

theorem exchange_allowed (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    allowed 5 (swapLabels i s) (swapLabels i g) e j = allowed 5 s g e j := by
  unfold allowed
  rw [exchange_state i s g hs hg e j he hj]
  simp only [swapLabels, List.length_map, List.getElem?_map]
  by_cases hjg : j < g.length
  · rw [List.getElem?_eq_getElem hjg]
    simp only [Option.map_some, Option.getD_some]
    exact congrArg (fun b => stateOK 5 s g e j && decide (j < g.length) && b)
      (exists_exchange i s hs e he _ ((masks_bounded g hg).1 _ (List.getElem_mem hjg)))
  · simp [hjg]

theorem exchange_rate (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    rate 5 (swapLabels i s) (swapLabels i g) e j = rate 5 s g e j := by
  unfold rate populations
  let f (b : ℕ) := ((lineages 5 (swapLabels i g) j).filter (fun a => below a b)).length.choose 2
  rw [((lineage_permutation i s hs ⟨e+1, by omega⟩).map f).sum_eq, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  unfold Function.comp f
  rw [((lineage_permutation i g hg ⟨j,hj⟩).filter
    (fun a => below a (exchange i b))).length_eq, List.filter_map, List.length_map]
  apply congrArg (fun t : List ℕ => t.length.choose 2)
  apply List.filter_congr
  intro a ha
  exact exchange_below i ⟨a,(masks_bounded g hg).2 ⟨j,hj⟩ a ha⟩
    ⟨b,(masks_bounded s hs).2 ⟨e+1, by omega⟩ b hb⟩

theorem exchange_transfer (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j k : ℕ)
    (he : e < 3) (hj : j ≤ k) (hk : k < 5) :
    transfer 5 (swapLabels i s) (swapLabels i g) e j k = transfer 5 s g e j k := by
  let span (a : ℕ) := (List.range a).map (· + j)
  have interval (u a : ℕ) (h : u ∈ span a) : u < a+j := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact Nat.add_lt_add_right (List.mem_range.mp hb) j
  have hm : (span (k-j)).all (allowed 5 (swapLabels i s) (swapLabels i g) e) =
      (span (k-j)).all (allowed 5 s g e) :=
    all_congr_on (fun u hu => exchange_allowed i s g hs hg e u he
      (by have := interval _ _ hu; omega))
  have hr : (span (k-j+1)).map (rate 5 (swapLabels i s) (swapLabels i g) e) =
      (span (k-j+1)).map (rate 5 s g e) :=
    List.map_congr_left (fun u hu => exchange_rate i s g hs hg e u he
      (by have := interval _ _ hu; omega))
  unfold transfer
  rw [exchange_state i s g hs hg e j he (by omega), hm, hr]

private theorem fold_congr {α : Type*} (l : List ℕ) (f h : α → ℕ → α)
    (he : ∀ a i, i ∈ l → f a i = h a i) (a : α) :
    l.foldl f a = l.foldl h a := by
  induction l generalizing a with
  | nil => rfl
  | cons i t ih =>
    rw [List.foldl_cons, List.foldl_cons, he a i (by simp)]
    apply ih
    exact fun z b hb => he z b (by simp [hb])

theorem exchange_polynomial (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) :
    rankedPolynomial 5 (swapLabels i s) (swapLabels i g) = rankedPolynomial 5 s g := by
  let step (s g : Ranking) (ps : List Poly) (e : ℕ) :=
    (List.range 5).map fun k =>
      ((List.range (k+1)).map fun j =>
        pmul (ps[j]?.getD []) (transfer 5 s g e j k)).flatten
  have eq (ps : List Poly) (e : ℕ) (he : e ∈ List.range (5-2)) :
      step (swapLabels i s) (swapLabels i g) ps e = step s g ps e := by
    apply List.map_congr_left
    intro k hk
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    exact congrArg (pmul (ps[j]?.getD [])) (exchange_transfer i s g hs hg e j k
      (List.mem_range.mp he) (Nat.le_of_lt_succ (List.mem_range.mp hj)) (List.mem_range.mp hk))
  unfold rankedPolynomial
  dsimp only
  rw [fold_congr _ _ _ eq]

end RankedForests
