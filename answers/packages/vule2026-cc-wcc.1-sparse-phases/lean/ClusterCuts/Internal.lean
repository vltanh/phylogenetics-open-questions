module

public import ClusterCuts.Bernoulli

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

@[expose] def across {V : Type} [DecidableEq V] (U : Finset (V × V)) (S A : Finset V) :=
  U.filter fun e => (e.1 ∈ A ∧ e.2 ∈ S \ A) ∨ (e.2 ∈ A ∧ e.1 ∈ S \ A)

private theorem across_ends {V : Type} [DecidableEq V] {U : Finset (V × V)}
    {S A : Finset V} {e : V × V} (ha : A ⊆ S) (he : e ∈ across U S A) :
    e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 := by
  rcases (mem_filter.mp he).2 with ⟨x,y⟩ | ⟨y,x⟩
  · obtain ⟨hy, hn⟩ := mem_sdiff.mp y
    exact ⟨ha x, hy, fun h => hn (h ▸ x)⟩
  · obtain ⟨hx, hn⟩ := mem_sdiff.mp x
    exact ⟨hx, ha y, fun h => hn (h.symm ▸ y)⟩

private theorem across_count {V : Type} [DecidableEq V] {U G : Finset (V × V)}
    {S A : Finset V} (ha : A ⊆ S) (hg : G ⊆ U)
    (orientation : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U)) :
    (G ∩ across U S A).card =
      ((A ×ˢ (S \ A)).filter fun e => e ∈ G ∨ e.swap ∈ G).card := by
  have noswap (e) (he : e ∈ across U S A) : e.swap ∉ U := by
    obtain ⟨x,y,hne⟩ := across_ends ha he
    exact (orientation _ x _ y hne).mp (mem_filter.mp he).1
  refine card_bij (fun e _ => if e.1 ∈ A then e else e.swap) ?_ ?_ ?_
  · intro e he
    obtain ⟨eg, eu⟩ := mem_inter.mp he
    rcases (mem_filter.mp eu).2 with ⟨x, y⟩ | ⟨y, x⟩
    · rw [ite_eq_left x]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨x, y⟩, .inl eg⟩
    · rw [ite_eq_right (mem_sdiff.mp x).2]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨y, x⟩, .inr (by simpa using eg)⟩
  · intro e he f hf hef
    have oe := noswap e (mem_inter.mp he).2
    have of' := noswap f (mem_inter.mp hf).2
    split_ifs at hef
    · exact hef
    · exact False.elim (of' (hef ▸ hg (mem_inter.mp he).1))
    · exact False.elim (oe (hef.symm ▸ hg (mem_inter.mp hf).1))
    · simpa using hef
  · intro e he
    obtain ⟨hp, h⟩ := mem_filter.mp he
    obtain ⟨x, y⟩ := mem_product.mp hp
    rcases h with h | h
    · exact ⟨e, mem_inter.mpr ⟨h, mem_filter.mpr ⟨hg h, .inl ⟨x, y⟩⟩⟩, ite_eq_left x⟩
    · refine ⟨e.swap, mem_inter.mpr ⟨h, mem_filter.mpr ⟨hg h, .inr ⟨x, y⟩⟩⟩, ?_⟩
      rw [Prod.fst_swap, ite_eq_right (mem_sdiff.mp y).2, Prod.swap_swap]

theorem across_size {V : Type} [DecidableEq V] {U : Finset (V × V)}
    {S A : Finset V} (ha : A ⊆ S)
    (orientation : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U)) :
    (across U S A).card = A.card * (S.card - A.card) := by
  have all (e) (he : e ∈ A ×ˢ (S \ A)) : e ∈ U ∨ e.swap ∈ U := by
    obtain ⟨x,y⟩ := mem_product.mp he
    obtain ⟨y, hn⟩ := mem_sdiff.mp y
    exact or_iff_not_imp_right.mpr fun h => (orientation _ (ha x) _ y
      (fun eq => hn (eq ▸ x))).mpr h
  have id := across_count ha (Subset.refl U) orientation
  rw [inter_eq_right.mpr (show across U S A ⊆ U from filter_subset ..),
    filter_true_of_mem all, card_product, card_sdiff_of_subset ha] at id
  exact id

theorem across_weight {V : Type} [DecidableEq V] {U G : Finset (V × V)}
    {S A : Finset V} (ha : A ⊆ S) (hg : G ⊆ U)
    (orientation : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U)) :
    cutWeight (weightGraph G) S A = ((G ∩ across U S A).card : ℝ) := by
  rw [across_count ha hg orientation, ← sum_boole, sum_product]
  rfl

theorem across_overlap {V : Type} [DecidableEq V] {U : Finset (V × V)}
    {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (orientation : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U)) :
    (across U S {x} ∩ across U S {y}).card ≤ 1 := by
  have endpoints : ∀ e ∈ across U S {x} ∩ across U S {y},
      e ∈ U ∧ (e = (x,y) ∨ e = (y,x)) := by
    rintro ⟨u,v⟩ he
    obtain ⟨a,b⟩ := mem_inter.mp he
    refine ⟨(mem_filter.mp a).1, ?_⟩
    have ha := (mem_filter.mp a).2
    have hb := (mem_filter.mp b).2
    simp only [mem_singleton] at ha hb
    rcases ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
  rw [card_le_one]
  intro e he d hd
  have sep := (orientation x hx y hy hne).mp
  obtain ⟨hp, rfl | rfl⟩ := endpoints e he <;>
    obtain ⟨hq, rfl | rfl⟩ := endpoints d hd <;>
    first | rfl | exact False.elim (sep hp hq) | exact False.elim (sep hq hp)

theorem internal_cut_binTail {V : Type} [DecidableEq V] (S A : Finset V)
    (U : Finset (V × V)) (p : V × V → ℝ) (q t : ℝ) (ha : A ⊆ S)
    (orientation : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U))
    (constant : ∀ e ∈ U, e.1 ∈ S → e.2 ∈ S → p e = q) :
    chance U p (fun G => cutWeight (weightGraph G) S A ≤ t) =
      binTail (A.card * (S.card - A.card)) q t := by
  have prob (e) (he : e ∈ across U S A) : p e = q := by
    obtain ⟨x,y,_⟩ := across_ends ha he
    exact constant e (mem_filter.mp he).1 x y
  rw [← across_size ha orientation,
    ← chance_binTail U p (across U S A) q t (filter_subset ..) prob]
  unfold chance
  refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
  intro G hg
  rw [across_weight ha (mem_powerset.mp hg) orientation]

theorem small_witness {V : Type} [DecidableEq V] {S : Finset V}
    {G : Finset (V × V)} {t : ℝ} (bad : ¬ Robust (weightGraph G) t S) :
    ∃ A ⊆ S, A.Nonempty ∧ A.card ≤ S.card/2 ∧ cutWeight (weightGraph G) S A ≤ t := by
  unfold Robust at bad
  push Not at bad
  obtain ⟨A, ⟨ne, sub⟩, cheap⟩ := bad
  by_cases small : A.card ≤ S.card/2
  · exact ⟨A, sub.1, ne, small, cheap⟩
  refine ⟨S \ A, sdiff_subset, sdiff_nonempty.mpr sub.2, ?_, ?_⟩
  · rw [card_sdiff_of_subset sub.1]
    omega
  · have same : cutWeight (weightGraph G) S (S \ A) = cutWeight (weightGraph G) S A := by
      unfold cutWeight weightGraph
      rw [Finset.sdiff_sdiff_eq_self sub.1, sum_comm]
      simp only [or_comm]
    exact same.trans_le cheap

theorem internal_failure_le {V : Type} [DecidableEq V] (S : Finset V)
    (m : ℕ) (size : S.card = m) (U : Finset (V × V)) (p : V × V → ℝ) (q t : ℝ)
    (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (orientation : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U))
    (constant : ∀ e ∈ U, e.1 ∈ S → e.2 ∈ S → p e = q) :
    chance U p (fun G => ¬ Robust (weightGraph G) t S) ≤
      (m : ℝ) * binTail (m - 1) q t +
        ∑ A ∈ S.powerset.filter (fun A => 2 ≤ A.card ∧ A.card ≤ m/2),
          binTail (A.card * (m - A.card)) q t := by
  subst m
  let sides := S.powerset.filter fun A => 2 ≤ A.card ∧ A.card ≤ S.card/2
  let low := fun (A : Finset V) (G : Finset (V × V)) => cutWeight (weightGraph G) S A ≤ t
  let one := fun G => ∃ x ∈ S, low {x} G
  let many := fun G => ∃ A ∈ sides, low A G
  have cover : chance U p (fun G => ¬ Robust (weightGraph G) t S) ≤
      chance U p (fun G => one G ∨ many G) := by
    apply chance_mono _ _ hp
    intro G _ bad
    obtain ⟨A, sub, ne, small, cheap⟩ := small_witness bad
    by_cases singleton : A.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.mp singleton
      exact .inl ⟨x, singleton_subset_iff.mp sub, cheap⟩
    · have pos := card_pos.mpr ne
      exact .inr ⟨A, mem_filter.mpr ⟨mem_powerset.mpr sub, by omega, small⟩, cheap⟩
  apply le_trans (cover.trans (chance_or_le U p hp one many))
  apply add_le_add
  · apply le_trans (chance_union_le U p hp S (fun x => low {x}))
    have single (x) (hx : x ∈ S) : chance U p (low {x}) = binTail (S.card - 1) q t := by
      simpa only [low, card_singleton, one_mul] using
        internal_cut_binTail S {x} U p q t (singleton_subset_iff.mpr hx) orientation constant
    exact le_of_eq (by rw [sum_congr rfl single, sum_const, nsmul_eq_mul])
  · apply le_trans (chance_union_le U p hp sides low)
    apply sum_le_sum
    intro A ha
    exact (internal_cut_binTail S A U p q t (mem_powerset.mp (mem_filter.mp ha).1)
      orientation constant).le

theorem internal_success_le {V : Type} [DecidableEq V] (S : Finset V)
    (m : ℕ) (size : S.card = m) (U : Finset (V × V)) (p : V × V → ℝ) (q t : ℝ)
    (hp : ∀ e ∈ U, p e ∈ Set.Icc 0 1)
    (orientation : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ((x,y) ∈ U ↔ (y,x) ∉ U))
    (constant : ∀ e ∈ U, e.1 ∈ S → e.2 ∈ S → p e = q)
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hq' : q < 1) (positive : 0 < (m : ℝ) * binTail (m - 1) q t) :
    chance U p (fun G => Robust (weightGraph G) t S) ≤
      1 / ((m : ℝ) * binTail (m - 1) q t) + q / (1 - q) := by
  subst m
  let D := fun x : V => across U S {x}
  have sub (x) (_ : x ∈ S) : D x ⊆ U := filter_subset ..
  have count (x) (hx : x ∈ S) : (D x).card = S.card - 1 := by
    unfold D
    rw [across_size (singleton_subset_iff.mpr hx) orientation, card_singleton, one_mul]
  have prob (x) (hx : x ∈ S) (e) (he : e ∈ D x) : p e = q := by
    obtain ⟨u,v,_⟩ := across_ends (singleton_subset_iff.mpr hx) he
    exact constant e (mem_filter.mp he).1 u v
  have overlap (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) :
      (D x ∩ D y).card ≤ 1 := across_overlap hx hy hne orientation
  apply le_trans _ (chance_no_low_le U p hp S D (S.card - 1) q t hq hq' sub count
    prob overlap positive)
  apply chance_mono U p hp
  intro G hg robust
  rintro ⟨x, hx, low⟩
  have side : ProperSide S {x} := by
    refine ⟨singleton_nonempty _, singleton_subset_iff.mpr hx, ?_⟩
    intro le
    have h := card_le_card le
    rw [card_singleton] at h
    omega
  have high := robust {x} side
  rw [across_weight side.2.1 hg orientation] at high
  exact high.not_ge low

end ClusterCuts
