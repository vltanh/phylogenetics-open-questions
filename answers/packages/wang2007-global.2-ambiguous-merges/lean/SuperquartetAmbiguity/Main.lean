module

public import SuperquartetAmbiguity.Defs

@[expose] public section

noncomputable section

open Finset

namespace SuperquartetAmbiguity

private theorem box_positive (b : Box) (L : Row) (h : InBox b L) (i : Fin 3) :
    0 < L i := (b.positive i).trans_le (h i).1

private theorem box_sum_positive (b : Box) (L : Row) (h : InBox b L) :
    0 < ∑ i, L i :=
  sum_pos (fun i _ => box_positive b L h i) univ_nonempty

private theorem rowPoly_positive (b : Box) (p : Row) (hp : RowPoly b p)
    (i : Fin 3) : 0 < p i := by
  by_contra! hi
  have he : p i = 0 := le_antisymm hi (hp.1.1 i)
  have hall (j : Fin 3) : p j ≤ 0 := by
    have h := hp.2 i j
    rw [he, mul_zero] at h
    exact nonpos_of_mul_nonpos_right h (b.positive i)
  have hz : ∑ j, p j ≤ 0 := sum_nonpos (fun j _ => hall j)
  linarith [hp.1.2]

theorem normalized_box_iff (b : Box) (p : Row) :
    RowPoly b p ↔ ∃ L : Row, InBox b L ∧ normalize L = p := by
  constructor
  · intro hp
    have hpos := rowPoly_positive b p hp
    obtain ⟨a, _, ha⟩ := exists_max_image (univ : Finset (Fin 3))
      (fun i => b.lower i / p i) univ_nonempty
    let D := b.lower a / p a
    have hD : 0 < D := div_pos (b.positive a) (hpos a)
    let L : Row := fun i => D * p i
    have hL : InBox b L := by
      intro i
      refine ⟨(div_le_iff₀ (hpos i)).mp (ha i (mem_univ i)), ?_⟩
      have h := (div_le_div_iff₀ (hpos a) (hpos i)).2 (hp.2 a i)
      exact (le_div_iff₀ (hpos i)).mp h
    have hsum : ∑ i, L i = D := by simp only [L, ← mul_sum, hp.1.2, mul_one]
    exact ⟨L, hL, funext (fun i => by simp [normalize, L, hsum, hD.ne'])⟩
  · rintro ⟨L, hL, rfl⟩
    have hz := box_sum_positive b L hL
    refine ⟨⟨fun i => div_nonneg (box_positive b L hL i).le hz.le, ?_⟩, fun i j => ?_⟩
    · simp only [normalize, ← sum_div, div_self hz.ne']
    · simp only [normalize, ← mul_div_assoc]
      have h := mul_le_mul (hL i).1 (hL j).2 (box_positive b L hL j).le
        (box_positive b L hL i).le
      exact div_le_div_of_nonneg_right (by simpa only [mul_comm (L i)] using h) hz.le

theorem normalization_scale_iff (b : Box) (p : Row) :
    RowPoly b p ↔ LiftedPoly b p := by
  constructor
  · intro hp
    obtain ⟨L, hL, rfl⟩ := (normalized_box_iff b p).1 hp
    have hz := box_sum_positive b L hL
    refine ⟨hp.1, (∑ i, L i)⁻¹, inv_nonneg.mpr hz.le, fun i => ?_⟩
    simpa only [normalize, div_eq_mul_inv] using
      And.intro (mul_le_mul_of_nonneg_right (hL i).1 (inv_nonneg.mpr hz.le))
        (mul_le_mul_of_nonneg_right (hL i).2 (inv_nonneg.mpr hz.le))
  · rintro ⟨hp, s, hs, h⟩
    have hspos : 0 < s := by
      by_contra! hn
      have he : s = 0 := le_antisymm hn hs
      have hz : ∑ i, p i ≤ 0 := sum_nonpos (fun i _ => by simpa [he] using (h i).2)
      linarith [hp.2]
    apply (normalized_box_iff b p).2
    let L : Row := fun i => p i / s
    have hL : InBox b L := fun i =>
      ⟨(le_div_iff₀ hspos).2 (h i).1, (div_le_iff₀ hspos).2 (h i).2⟩
    have hsum : ∑ i, L i = 1 / s := by simp only [L, ← sum_div, hp.2]
    refine ⟨L, hL, funext (fun i => ?_)⟩
    simp [normalize, hsum, L, hspos.ne']

private theorem sum_update (f L : Row) (i : Fin 3) (x : ℝ) :
    ∑ j, f j * Function.update L i x j =
      (∑ j ∈ univ.erase i, f j * L j) + f i * x := by
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
  apply congrArg (· + f i * x)
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem upper_endpoint (b : Box) (c L : Row) (i : Fin 3) (hL : InBox b L) :
    ∃ x, (x = b.lower i ∨ x = b.upper i) ∧
      InBox b (Function.update L i x) ∧ weighted c L ≤ weighted c (Function.update L i x) := by
  let A := ∑ j ∈ univ.erase i, c j * L j
  let B := ∑ j ∈ univ.erase i, L j
  have hbox (x : ℝ) (hx : b.lower i ≤ x ∧ x ≤ b.upper i) :
      InBox b (Function.update L i x) := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hx
    · simpa [Function.update_of_ne hj] using hL j
  have hd (x : ℝ) : ∑ j, Function.update L i x j = B + x := by
    simpa only [one_mul, B] using sum_update (fun _ => 1) L i x
  have hs (x : ℝ) : weighted c (Function.update L i x) = (A + c i * x) / (B + x) := by
    unfold weighted
    simp only [normalize, ← mul_div_assoc, ← sum_div, sum_update, hd, A]
  have hself : Function.update L i (L i) = L := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [Function.update_of_ne hj]
  have hl : 0 < B + L i := by
    rw [← hd, hself]
    exact box_sum_positive b L hL
  have hxle (x : ℝ) (hx : b.lower i ≤ x ∧ x ≤ b.upper i)
      (hsign : 0 ≤ (c i * B - A) * (x - L i)) :
      weighted c L ≤ weighted c (Function.update L i x) := by
    have hxpos := box_sum_positive b _ (hbox x hx)
    rw [hd] at hxpos
    have hLformula := hs (L i)
    rw [hself] at hLformula
    rw [hLformula, hs]
    apply (div_le_div_iff₀ hl hxpos).2
    nlinarith only [hsign]
  by_cases hg : 0 ≤ c i * B - A
  · have hb : b.lower i ≤ b.upper i ∧ b.upper i ≤ b.upper i := ⟨b.ordered i, le_rfl⟩
    exact ⟨b.upper i, Or.inr rfl, hbox _ hb,
      hxle _ hb (mul_nonneg hg (sub_nonneg.mpr (hL i).2))⟩
  · have hb : b.lower i ≤ b.lower i ∧ b.lower i ≤ b.upper i := ⟨le_rfl, b.ordered i⟩
    exact ⟨b.lower i, Or.inl rfl, hbox _ hb,
      hxle _ hb (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hg) (sub_nonpos.mpr (hL i).1))⟩

private theorem round_up (b : Box) (c : Row) (s : Finset (Fin 3)) (L : Row) (hL : InBox b L) :
    ∃ H : Row, InBox b H ∧ (∀ i ∈ s, H i = b.lower i ∨ H i = b.upper i) ∧
      weighted c L ≤ weighted c H := by
  induction s using Finset.induction_on with
  | empty => exact ⟨L, hL, by simp, le_rfl⟩
  | insert i s hi ih =>
    obtain ⟨H, hH, hcorn, hle⟩ := ih
    obtain ⟨x, hx, hbox, hbound⟩ := upper_endpoint b c H i hH
    refine ⟨Function.update H i x, hbox, ?_, hle.trans hbound⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa using hx
    · simpa [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))] using hcorn j hj

private theorem upper_corner (b : Box) (c : Row) :
    ∃ H : Row, Corner b H ∧ ∀ L : Row, InBox b L → weighted c L ≤ weighted c H := by
  let chooseRow (f : Fin 3 → Bool) : Row := fun i => if f i then b.upper i else b.lower i
  obtain ⟨choice, _, hmax⟩ := exists_max_image (univ : Finset (Fin 3 → Bool))
    (fun f => weighted c (chooseRow f)) univ_nonempty
  refine ⟨chooseRow choice, fun i => ?_, fun L hL => ?_⟩
  · simp only [chooseRow]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · obtain ⟨H, _, hcorn, hle⟩ := round_up b c univ L hL
    let f (i : Fin 3) : Bool := decide (H i = b.upper i)
    have h : chooseRow f = H := by
      funext i
      by_cases hhi : H i = b.upper i
      · simp only [chooseRow, f, decide_eq_true_eq, hhi, ite_true]
      · have hlo := (hcorn i (mem_univ i)).resolve_right hhi
        simpa only [chooseRow, f, decide_eq_true_eq, hhi, ite_false] using hlo.symm
    exact hle.trans (by simpa only [h] using hmax f (mem_univ f))

theorem corner_extrema (b : Box) (c : Row) :
    ∃ lo hi : Row, Corner b lo ∧ Corner b hi ∧
      ∀ L : Row, InBox b L → weighted c lo ≤ weighted c L ∧ weighted c L ≤ weighted c hi := by
  obtain ⟨hi, hhi, hupper⟩ := upper_corner b c
  obtain ⟨lo, hlo, hlower⟩ := upper_corner b (fun i => -c i)
  refine ⟨lo, hi, hlo, hhi, fun L hL => ⟨?_, hupper L hL⟩⟩
  have hneg (R : Row) : weighted (fun i => -c i) R = -weighted c R := by
    simp only [weighted, neg_mul, sum_neg_distrib]
  have hh := hlower L hL
  rw [hneg, hneg] at hh
  linarith

variable {Q E : Type*} [DecidableEq Q] [LinearOrder E]

omit [DecidableEq Q] [LinearOrder E] in
theorem aggregate_corner_extrema (boxes : Q → Box) (s : Stage Q E) (a b : E) :
    ∃ lo hi : Q → Row,
      (∀ q, Corner (boxes q) (lo q) ∧ Corner (boxes q) (hi q)) ∧
      ∀ L : Q → Row, (∀ q, InBox (boxes q) (L q)) →
        score s (fun q => normalize (lo q)) a - score s (fun q => normalize (lo q)) b ≤
          score s (fun q => normalize (L q)) a - score s (fun q => normalize (L q)) b ∧
        score s (fun q => normalize (L q)) a - score s (fun q => normalize (L q)) b ≤
          score s (fun q => normalize (hi q)) a - score s (fun q => normalize (hi q)) b := by
  let c (q : Q) : Row := fun i => s.coefficient a q i - s.coefficient b q i
  have hq (q : Q) := corner_extrema (boxes q) (c q)
  choose lo hi hlo hhi h using hq
  refine ⟨lo, hi, fun q => ⟨hlo q, hhi q⟩, fun L hL => ?_⟩
  have he (R : Q → Row) : score s (fun q => normalize (R q)) a -
      score s (fun q => normalize (R q)) b = ∑ q ∈ s.keys, weighted (c q) (R q) := by
    simp only [score, weighted, c, sub_mul, sum_sub_distrib]
  simp only [he]
  exact ⟨sum_le_sum (fun q _ => (h q (L q) (hL q)).1),
    sum_le_sum (fun q _ => (h q (L q) (hL q)).2)⟩

theorem prefix_program_iff (boxes : Q → Box) (keys : Finset Q)
    (history : List (Stage Q E)) (keysCover : ∀ s ∈ history, s.keys ⊆ keys) :
    Program boxes keys history ↔ Realized boxes history := by
  classical
  constructor
  · rintro ⟨p, δ, hδ, _, hp, hwin⟩
    have hlocal (q : Q) : ∃ L : Row, InBox (boxes q) L ∧
        (q ∈ keys → normalize L = p q) := by
      by_cases hq : q ∈ keys
      · obtain ⟨L, hL, he⟩ := (normalized_box_iff _ _).1 (hp q hq)
        exact ⟨L, hL, fun _ => he⟩
      · exact ⟨(boxes q).lower, fun i => ⟨le_rfl, (boxes q).ordered i⟩, fun h => (hq h).elim⟩
    choose L hL he using hlocal
    refine ⟨L, hL, fun s hs => ⟨(hwin s hs).1, fun e hm hne => ?_⟩⟩
    have hscore (r : E) : score s (fun q => normalize (L q)) r = score s p r := by
      apply sum_congr rfl
      intro q hq
      dsimp only
      rw [he q (keysCover s hs hq)]
    rw [hscore e, hscore s.chosen]
    have hd := (hwin s hs).2 e hm hne
    split_ifs at hd ⊢ <;> linarith
  · rintro ⟨L, hL, hwin⟩
    let p (q : Q) := normalize (L q)
    let margin (s : Stage Q E) (e : E) : ℝ :=
      if e < s.chosen then score s p s.chosen - score s p e else 1
    let margins : Finset ℝ := insert 1 (history.toFinset.biUnion
      (fun s => s.candidates.image (margin s)))
    have hnonempty : margins.Nonempty := ⟨1, mem_insert_self _ _⟩
    have hm (s : Stage Q E) (hs : s ∈ history) (e : E) (he : e ∈ s.candidates) :
        margin s e ∈ margins := by
      apply mem_insert_of_mem
      exact mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr hs, mem_image_of_mem _ he⟩
    have hpos (x : ℝ) (hx : x ∈ margins) : 0 < x := by
      rcases mem_insert.mp hx with rfl | hx
      · norm_num
      · obtain ⟨s, hs, hx⟩ := mem_biUnion.mp hx
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        by_cases hlt : e < s.chosen
        · have hh := (hwin s (List.mem_toFinset.mp hs)).2 e he hlt.ne
          simp only [hlt, ite_true] at hh
          simpa only [margin, hlt, ite_true] using sub_pos.mpr hh
        · simp [margin, hlt]
    let δ := margins.min' hnonempty
    have hδ : 0 < δ := hpos _ (min'_mem _ _)
    have hδ1 : δ ≤ 1 := min'_le _ _ (mem_insert_self _ _)
    refine ⟨p, δ, hδ, hδ1, fun q _ => (normalized_box_iff _ _).2 ⟨L q, hL q, rfl⟩,
      fun s hs => ⟨(hwin s hs).1, fun e he hne => ?_⟩⟩
    by_cases hlt : e < s.chosen
    · simpa [hlt, margin] using (min'_le margins (margin s e) (hm s hs e he))
    · simpa [hlt, sub_nonneg] using (hwin s hs).2 e he hne

/-- The modeled completed histories obey the component merge rules.
    The topology map sends each completed history to its unrooted split set. -/
theorem output_set_exact {T : Type*} (boxes : Q → Box)
    (histories : Set (List (Stage Q E))) (topology : List (Stage Q E) → T)
    (keys : List (Stage Q E) → Finset Q)
    (keysCover : ∀ history ∈ histories, ∀ s ∈ history, s.keys ⊆ keys history) :
    {t | ∃ h ∈ histories, topology h = t ∧ Program boxes (keys h) h} =
      {t | ∃ h ∈ histories, topology h = t ∧ Realized boxes h} := by
  ext t
  constructor
  · rintro ⟨h, hh, ht, hp⟩
    exact ⟨h, hh, ht, (prefix_program_iff boxes (keys h) h (keysCover h hh)).1 hp⟩
  · rintro ⟨h, hh, ht, hp⟩
    exact ⟨h, hh, ht, (prefix_program_iff boxes (keys h) h (keysCover h hh)).2 hp⟩

omit [DecidableEq Q] in
/-- Score comparison for the target-tree construction. Every cherry displays
    the selected split throughout its support. A noncherry has at least one
    discordant quartet despite having the same number of contributions. -/
theorem target_cherry_strict (H : ℝ) (height : 1 < H)
    (cherry other : Finset Q) (nEqual : cherry.card = other.card)
    (displays : Q → Prop) [DecidablePred displays]
    (discordant : ∃ q ∈ other, ¬ displays q) :
    (∑ q ∈ other, if displays q then H / (H+2) else 1 / (H+2)) <
      (∑ _q ∈ cherry, H / (H+2)) := by
  have hd : 0 < H+2 := by linarith
  have hlt : 1 / (H+2) < H / (H+2) := div_lt_div_of_pos_right height hd
  obtain ⟨q, hq, hn⟩ := discordant
  calc
    _ < ∑ _q ∈ other, H / (H+2) := by
      apply sum_lt_sum
      · intro r _
        split <;> linarith
      · exact ⟨q, hq, by simpa only [ite_eq_right hn] using hlt⟩
    _ = _ := by simp [← nEqual]

/-- The two blocking comparisons obtained from the fixed six-leaf rows.
    The exact Python checker evaluates the two numerical coefficients from
    the raw table and checks the remaining rivals and endpoint conventions. -/
theorem shared_row_excludes_prefix (x : ℝ)
    (first : 0 ≤ (4247 : ℝ)/9360 - x)
    (second : 0 < x - (97 : ℝ)/180) : False := by
  linarith

end SuperquartetAmbiguity
