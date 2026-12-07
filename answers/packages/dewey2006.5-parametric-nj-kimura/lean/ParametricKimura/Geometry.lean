import ParametricKimura.Defs

open Finset Filter Set
open scoped BigOperators Topology

namespace ParametricKimura

private theorem value_sum {I : Type*} [Fintype I] {d : ℕ}
    (c : Summary d) (u : I → Summary d) : value c (tupleSum u) = ∑ i, value c (u i) := by
  unfold value tupleSum
  simp_rw [mul_sum]
  exact sum_comm

private theorem sum_update_tuple {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (u : I → Summary d) (i : I) (x : Summary d) (j : Fin d) :
    tupleSum (Function.update u i x) j = tupleSum u j + x j - u i j := by
  unfold tupleSum
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)]
  have others : (∑ a ∈ (univ : Finset I).erase i, Function.update u i x a j) =
      ∑ a ∈ (univ : Finset I).erase i, u a j := by
    refine sum_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (ne_of_mem_erase ha)]
  rw [others, Function.update_self]
  ring

private theorem selected_summand_unique {I : Type*} [Fintype I] {d : ℕ}
    (s : I → Set (Summary d)) (u : I → Summary d) (c : Summary d)
    (inside : ∀ i, u i ∈ s i)
    (expose : ∀ y ∈ sumSet s, y ≠ tupleSum u → value c y < value c (tupleSum u))
    (i : I) (v : Summary d) (hv : v ∈ s i) (ne : v ≠ u i) :
    value c v < value c (u i) := by
  classical
  let alt := Function.update u i v
  have inSet : tupleSum alt ∈ sumSet s := by
    refine ⟨alt, ?_, rfl⟩
    intro a
    by_cases eq : a = i
    · subst a
      simpa [alt] using hv
    · simpa [alt, Function.update_of_ne eq] using inside a
  have different : tupleSum alt ≠ tupleSum u := by
    intro eq
    apply ne
    funext j
    have same := congrFun eq j
    rw [sum_update_tuple] at same
    linarith
  have lowers := expose _ inSet different
  rw [value_sum, value_sum, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i)] at lowers
  have others : (∑ a ∈ (univ : Finset I).erase i, value c (alt a)) =
      ∑ a ∈ (univ : Finset I).erase i, value c (u a) := by
    refine sum_congr rfl fun a ha => ?_
    unfold alt
    rw [Function.update_of_ne (ne_of_mem_erase ha)]
  rw [others] at lowers
  change (∑ a ∈ (univ : Finset I).erase i, value c (u a)) + value c (Function.update u i v i) < _ at lowers
  rw [Function.update_self] at lowers
  linarith

theorem uniquely_exposed_tuple {I : Type*} [Fintype I] {d : ℕ}
    (s : I → Set (Summary d)) (v : Summary d)
    (h : exposed (sumSet s) v) :
    ∃! u : I → Summary d, (∀ i, u i ∈ s i) ∧ tupleSum u = v := by
  obtain ⟨⟨u, hu, rfl⟩, c, hwin⟩ := h
  refine ⟨u, ⟨hu,rfl⟩, ?_⟩
  rintro w ⟨hw, eq⟩
  funext i
  by_contra ne
  have first := selected_summand_unique s u c hu hwin i (w i) (hw i) ne
  have other : ∀ y ∈ sumSet s, y ≠ tupleSum w → value c y < value c (tupleSum w) := by rwa [eq]
  have second := selected_summand_unique s w c hw other i (u i) (hu i) (Ne.symm ne)
  exact (lt_asymm first) second

private theorem value_affine {d : ℕ} (c u y : Summary d) (t : ℝ) :
    value (fun j => c j + t * u j) y = value c y + t * value u y := by
  unfold value
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem score_line_constant {d : ℕ} (s : Set (Summary d)) (c u : Summary d)
    (a b t₁ t₂ : ℝ) (x : Summary d)
    (ht₁ : t₁ ∈ Set.Ioo a b) (ht₂ : t₂ ∈ Set.Ioo a b)
    (hcuts : ∀ y ∈ s, ∀ z ∈ s, value u y ≠ value u z →
      ∀ t ∈ Set.Ioo a b, value (fun j => c j + t * u j) y ≠
                              value (fun j => c j + t * u j) z)
    (hx : selects s (fun j => c j + t₁ * u j) x) :
    selects s (fun j => c j + t₂ * u j) x := by
  refine ⟨hx.1, fun y hy => ?_⟩
  have first := hx.2 y hy
  by_cases parallel : value u y = value u x
  · simp_rw [value_affine, parallel] at first ⊢
    exact ⟨by linarith [first.1], fun backward => by linarith [first.2 backward]⟩
  · let g := fun t : ℝ => (value c y - value c x) + t * (value u y - value u x)
    have diff (t : ℝ) : g t = value (fun j => c j + t * u j) y - value (fun j => c j + t * u j) x := by
      rw [value_affine, value_affine]
      unfold g
      ring
    have neg : g t₁ < 0 := by
      rw [diff, sub_neg]
      exact lt_of_le_of_ne first.1 (hcuts y hy x hx.1 parallel t₁ ht₁)
    have neg₂ : g t₂ < 0 := by
      by_contra! opposite
      have continuous : Continuous g := by unfold g; fun_prop
      have absent : ∀ t ∈ Set.Ioo a b, g t ≠ 0 := by
        intro t ht eq
        exact hcuts y hy x hx.1 parallel t ht (sub_eq_zero.mp ((diff t).symm.trans eq))
      by_cases ordered : t₁ ≤ t₂
      · obtain ⟨t, bounds, zero⟩ :=
          intermediate_value_Icc ordered continuous.continuousOn (show (0 : ℝ) ∈ Icc (g t₁) (g t₂) from ⟨neg.le,opposite⟩)
        exact absent t ⟨ht₁.1.trans_le bounds.1,bounds.2.trans_lt ht₂.2⟩ zero
      · obtain ⟨t, bounds, zero⟩ :=
          intermediate_value_Icc' (le_of_not_ge ordered) continuous.continuousOn
            (show (0 : ℝ) ∈ Icc (g t₁) (g t₂) from ⟨neg.le,opposite⟩)
        exact absent t ⟨ht₂.1.trans_le bounds.1,bounds.2.trans_lt ht₁.2⟩ zero
    rw [diff, sub_neg] at neg₂
    exact ⟨neg₂.le, fun _ => neg₂⟩

private def perturbed {d : ℕ} (c : Summary d) (t : ℝ) : Summary d :=
  fun i => c i - t^(i.val+1)

private theorem perturbed_zero {d : ℕ} (c : Summary d) : perturbed c 0 = c := by
  funext i
  simp [perturbed]

private theorem continuous_value_perturbed {d : ℕ} (c y : Summary d) :
    Continuous (fun t => value (perturbed c t) y) := by
  unfold value perturbed
  fun_prop

private theorem lex_compare {d : ℕ} {x y : Summary d} (ne : x ≠ y) :
    lexBefore x y ∨ lexBefore y x := by
  rcases lt_or_gt_of_ne (show toLex x ≠ toLex y from fun e => ne (toLex.injective e)) with less | greater
  · obtain ⟨i, equal, strict⟩ := less
    exact Or.inl ⟨i,strict,equal⟩
  · obtain ⟨i, equal, strict⟩ := greater
    exact Or.inr ⟨i,strict,equal⟩

private theorem tie_eventually {d : ℕ} (c x y : Summary d)
    (tie : value c x = value c y) (priority : lexBefore x y) :
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), value (perturbed c t) y < value (perturbed c t) x := by
  obtain ⟨i, less, equal⟩ := priority
  let normalized := fun t : ℝ => ∑ j : Fin d, t^(j.val-i.val) * (y j - x j)
  have cont : Continuous normalized := by unfold normalized; fun_prop
  have leading : normalized 0 = y i - x i := by
    unfold normalized
    rw [sum_eq_single i]
    · simp
    · intro j _ different
      rcases lt_or_gt_of_ne different with before | after
      · simp [equal j before]
      · have exponent : j.val - i.val ≠ 0 := by omega
        simp [zero_pow exponent]
    · simp
  have positive : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < normalized t := by
    exact continuousAt_const.eventually_lt cont.continuousAt (leading ▸ sub_pos.mpr less)
  have expansion (t : ℝ) :
      value (perturbed c t) x - value (perturbed c t) y =
        t^(i.val+1) * normalized t := by
    have diff : value (perturbed c t) x - value (perturbed c t) y =
        value c x - value c y + ∑ j : Fin d, t^(j.val+1) * (y j - x j) := by
      unfold value perturbed
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [diff, tie, sub_self, zero_add]
    unfold normalized
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases before : j < i
    · simp [equal j before]
    · rw [← mul_assoc, ← pow_add]
      congr 2
      omega
  filter_upwards [positive.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))] with t hp ht
  exact sub_pos.mp ((expansion t).symm ▸ mul_pos (pow_pos ht _) hp)

private theorem eventually_preferred {d : ℕ} (s : Set (Summary d)) (c x : Summary d)
    (hf : s.Finite) (hx : selects s c x) :
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ),
      ∀ y ∈ s, y ≠ x → value (perturbed c t) y < value (perturbed c t) x := by
  apply hf.eventually_all.mpr
  intro y hy
  by_cases ne : y = x
  · subst y
    simp
  · have winner := (hx.2 y hy).1
    by_cases tie : value c y = value c x
    · have preference : lexBefore x y :=
        (lex_compare (Ne.symm ne)).resolve_right fun earlier => ne_of_lt ((hx.2 y hy).2 earlier) tie
      filter_upwards [tie_eventually c x y tie.symm preference] with t h _
      exact h
    · have strict : value c y < value c x := lt_of_le_of_ne winner tie
      have atZero : value (perturbed c 0) y < value (perturbed c 0) x := by
        simpa [perturbed_zero] using strict
      have order := (continuous_value_perturbed c y).continuousAt.eventually_lt
        (continuous_value_perturbed c x).continuousAt atZero
      filter_upwards [order.filter_mono nhdsWithin_le_nhds] with t h _
      exact h

private theorem selected_exposed {d : ℕ} (s : Set (Summary d)) (c x : Summary d)
    (hf : s.Finite) (hx : selects s c x) : exposed s x := by
  let : NeBot (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, ht⟩ := (eventually_preferred s c x hf hx).exists
  exact ⟨hx.1, perturbed c t, ht⟩

theorem shared_lex_exposes {I : Type*} [Fintype I] {d : ℕ}
    (s : I → Set (Summary d)) (c : Summary d) (u : I → Summary d)
    (hfinite : ∀ i, (s i).Finite) (h : ∀ i, selects (s i) c (u i)) :
    exposed (sumSet s) (tupleSum u) ∧ selects (sumSet s) c (tupleSum u) := by
  let : NeBot (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have selected : tupleSum u ∈ sumSet s := ⟨u, fun i => (h i).1, rfl⟩
  have shared : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ),
      ∀ i, ∀ y ∈ s i, y ≠ u i → value (perturbed c t) y < value (perturbed c t) (u i) := by
    simpa using (Set.finite_univ : (Set.univ : Set I).Finite).eventually_all.mpr
      (fun i _ => eventually_preferred (s i) c (u i) (hfinite i) (h i))
  have whole (t : ℝ)
      (strict : ∀ i, ∀ y ∈ s i, y ≠ u i → value (perturbed c t) y < value (perturbed c t) (u i))
      (y : Summary d) (hy : y ∈ sumSet s) (ne : y ≠ tupleSum u) :
      value (perturbed c t) y < value (perturbed c t) (tupleSum u) := by
    obtain ⟨w, hw, rfl⟩ := hy
    rw [value_sum,value_sum]
    apply sum_lt_sum
    · intro i _
      by_cases eq : w i = u i
      · rw [eq]
      · exact (strict i (w i) (hw i) eq).le
    · have different : ∃ i, w i ≠ u i := by
        by_contra! same
        exact ne (congrArg tupleSum (funext same))
      obtain ⟨i, hi⟩ := different
      exact ⟨i,mem_univ _,strict i (w i) (hw i) hi⟩
  obtain ⟨t, ht⟩ := shared.exists
  refine ⟨⟨selected,perturbed c t,whole t ht⟩, selected, ?_⟩
  intro y hy
  have value_le : value c y ≤ value c (tupleSum u) := by
    obtain ⟨w, hw, rfl⟩ := hy
    rw [value_sum,value_sum]
    exact sum_le_sum fun i _ => ((h i).2 (w i) (hw i)).1
  refine ⟨value_le, fun earlier => lt_of_le_of_ne value_le ?_⟩
  intro tie
  have ne : y ≠ tupleSum u := by
    intro eq
    rw [eq] at earlier
    obtain ⟨i, bad, _⟩ := earlier
    exact lt_irrefl _ bad
  obtain ⟨suitable, all, contradiction⟩ := (shared.and (tie_eventually c y (tupleSum u) tie earlier)).exists
  exact (lt_asymm (whole suitable all y hy ne)) contradiction

private theorem finite_has_lex_winner {d : ℕ} (s : Set (Summary d)) (c : Summary d)
    (hf : s.Finite) (nonempty : s.Nonempty) : ∃ x, selects s c x := by
  classical
  have points : hf.toFinset.Nonempty := by simpa [Set.Finite.toFinset_nonempty] using nonempty
  obtain ⟨x, hx, win⟩ := exists_max_image hf.toFinset (value c) points
  let tied := hf.toFinset.filter (fun y => value c y = value c x)
  have available : tied.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨y, hy, first⟩ := exists_min_image tied (fun y => toLex y) available
  obtain ⟨member, highest⟩ := mem_filter.mp hy
  refine ⟨y, hf.mem_toFinset.mp member, fun z hz => ?_⟩
  have within := hf.mem_toFinset.mpr hz
  have below : value c z ≤ value c y := highest ▸ win z within
  refine ⟨below, fun priority => lt_of_le_of_ne below ?_⟩
  intro tie
  have order := first z (mem_filter.mpr ⟨within,tie.trans highest⟩)
  obtain ⟨i, equal, less⟩ := priority
  exact (not_lt_of_ge order) (show toLex z < toLex y from ⟨i,less,equal⟩)

theorem restricted_vertex_test {d : ℕ} (s cset : Set (Summary d))
    (v : Summary d) (hf : s.Finite) (hv : exposed s v) :
    (∃ c ∈ cset, selects s c v) ↔
    (∃ c ∈ cset, ∀ u, exposed s u →
        value c u ≤ value c v ∧ (lexBefore u v → value c u < value c v)) := by
  constructor
  · rintro ⟨c,hc,hs⟩
    exact ⟨c,hc,fun u hu => hs.2 u hu.1⟩
  · rintro ⟨c,hc,control⟩
    obtain ⟨x,hx⟩ := finite_has_lex_winner s c hf ⟨v,hv.1⟩
    have result := control x (selected_exposed s c x hf hx)
    have against := hx.2 v hv.1
    have same : value c x = value c v := le_antisymm result.1 against.1
    have eq : x = v := by
      by_contra ne
      rcases lex_compare ne with less | greater
      · exact (ne_of_lt (result.2 less)) same
      · exact (ne_of_lt (against.2 greater)) same.symm
    exact ⟨c,hc,eq ▸ hx⟩

end ParametricKimura
