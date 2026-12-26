module

public import AdaptiveSurvey.Defs

@[expose] public section

set_option autoImplicit false

namespace AdaptiveSurvey

open scoped BigOperators

private theorem lower_le {A I : Type} [Fintype I] [Nonempty I]
    (p : I → A → ℝ) (i : I) (a : A) : lowerPoint p a ≤ p i a :=
  Finset.inf'_le _ (Finset.mem_univ i)

private theorem le_lower {A I : Type} [Fintype I] [Nonempty I]
    {p : I → A → ℝ} (a : A) {x : ℝ} (h : ∀ i, x ≤ p i a) : x ≤ lowerPoint p a :=
  Finset.le_inf' Finset.univ_nonempty _ fun i _ => h i

private theorem sum_offset {A : Type} [Fintype A] {lo p : A → ℝ}
    (hp : simplex p) : (∑ a, (p a - lo a)) = radius lo := by
  rw [Finset.sum_sub_distrib, hp.2, radius]

private theorem decompose {A : Type} [Fintype A] {lo p : A → ℝ}
    (hlo : ∀ a, 0 ≤ lo a) (hp : simplex p) (hle : ∀ a, lo a ≤ p a)
    (hr : 0 < radius lo) :
    (∀ a, 0 ≤ localMass lo p a) ∧ (∑ a, localMass lo p a) = 1 ∧
      (∀ a, simplex (localVertex lo a)) ∧
      ∀ a, (∑ j, localMass lo p j * localVertex lo j a) = p a := by
  classical
  have hmass a : 0 ≤ localMass lo p a := div_nonneg (sub_nonneg.mpr (hle a)) hr.le
  have hsum : (∑ a, localMass lo p a) = 1 := by
    simp only [localMass, ← Finset.sum_div, sum_offset hp, div_self hr.ne']
  refine ⟨hmass, hsum, ?_, ?_⟩
  · intro j
    refine ⟨fun a => add_nonneg (hlo a) (by split <;> linarith), ?_⟩
    simp [localVertex, Finset.sum_add_distrib, Finset.sum_ite_eq', radius]
  · intro a
    simp only [localVertex, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [localMass, div_mul_cancel₀ _ hr.ne']
    ring

theorem local_martingale {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (i : I)
    (hr : 0 < radius (lowerPoint p)) :
    (∀ j, 0 ≤ localMass (lowerPoint p) (p i) j) ∧
      (∑ j : A, localMass (lowerPoint p) (p i) j) = 1 ∧
      (∀ j, simplex (localVertex (lowerPoint p) j)) ∧
      ∀ a, (∑ j : A, localMass (lowerPoint p) (p i) j *
        localVertex (lowerPoint p) j a) = p i a := by
  exact decompose (fun a => le_lower a fun k => (hp k).1 a) (hp i) (lower_le p i) hr

theorem quadratic_gap {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (i : I) :
    localJensen dotSquare (lowerPoint p) (p i) - dotSquare (p i) =
      (radius (lowerPoint p))^2 - dotSquare (fun a => p i a - lowerPoint p a) := by
  classical
  let lo := lowerPoint p
  let v := p i
  have hle : ∀ a, lo a ≤ v a := lower_le p i
  have hoff : (∑ a, (v a - lo a)) = radius lo := sum_offset (hp i)
  have hr : 0 ≤ radius lo := hoff ▸ Finset.sum_nonneg fun a _ => sub_nonneg.mpr (hle a)
  change localJensen dotSquare lo v - dotSquare v =
    (radius lo)^2 - dotSquare (fun a => v a - lo a)
  rcases hr.eq_or_lt with hz | hr
  · have heq (a : A) : v a - lo a = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sub_nonneg.mpr (hle b))).mp
        (hoff.trans hz.symm) a (Finset.mem_univ a)
    simp [localJensen, ← hz, dotSquare, heq]
  · have hs := (decompose (fun a => le_lower a fun k => (hp k).1 a) (hp i) hle hr).2.1
    have hvertex (j : A) :
        dotSquare (localVertex lo j) = dotSquare lo + (2 * lo j * radius lo + (radius lo)^2) := by
      simp only [dotSquare, localVertex]
      have hj : (∑ a : A, if a = j then 2 * lo a * radius lo + (radius lo)^2 else 0) =
          2 * lo j * radius lo + (radius lo)^2 := by simp
      rw [← hj, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with ha
      · subst a
        ring
      · ring
    have hterm (j : A) : localMass lo v j * (2 * lo j * radius lo + (radius lo)^2) =
        2 * lo j * (v j - lo j) + radius lo * (v j - lo j) := by
      rw [localMass]
      field_simp [hr.ne']
    change (∑ a, localMass lo v a) = 1 at hs
    simp only [localJensen, ite_eq_right hr.ne']
    simp only [hvertex, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, hterm,
      ← Finset.mul_sum, hoff]
    have hid (a : A) : 2 * lo a * (v a - lo a) = (v a)^2 - (lo a)^2 - (v a - lo a)^2 := by
      ring
    simp only [hid, Finset.sum_sub_distrib, dotSquare]
    ring

theorem nested_envelope {A I J : Type} [Fintype A] [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (indices : J → I)
    (g : (A → ℝ) → ℝ) (hg : ConvexOn ℝ {z | simplex z} g) (j : J) :
    localJensen g (lowerPoint fun j => p (indices j)) (p (indices j)) ≤
      localJensen g (lowerPoint p) (p (indices j)) := by
  classical
  let lo := lowerPoint p
  let child := lowerPoint (fun k => p (indices k))
  let z := p (indices j)
  have hlo : ∀ a, 0 ≤ lo a := fun a => le_lower a fun k => (hp k).1 a
  have hc : ∀ a, 0 ≤ child a := fun a => le_lower a fun k => (hp (indices k)).1 a
  have hlc : ∀ a, lo a ≤ child a := fun a => le_lower a fun k => lower_le p (indices k) a
  have hcz : ∀ a, child a ≤ z a := lower_le (fun k => p (indices k)) j
  have hz : simplex z := hp (indices j)
  have hchild : 0 ≤ radius child := by
    rw [← sum_offset hz]
    exact Finset.sum_nonneg fun a _ => sub_nonneg.mpr (hcz a)
  have hrad : radius child ≤ radius lo :=
    sub_le_sub_left (Finset.sum_le_sum fun a _ => hlc a) 1
  change localJensen g child z ≤ localJensen g lo z
  rcases (hchild.trans hrad).eq_or_lt with hzero | hr
  · have hc0 : radius child = 0 := le_antisymm (hrad.trans hzero.ge) hchild
    simp [localJensen, ← hzero, hc0]
  · let env (v : A → ℝ) := ∑ a, localMass lo v a * g (localVertex lo a)
    have henv (v : A → ℝ) (hv : simplex v) (h : ∀ a, lo a ≤ v a) : g v ≤ env v := by
      obtain ⟨hm, hs, hv', havg⟩ := decompose hlo hv h hr
      have hmean : (∑ a, localMass lo v a • localVertex lo a) = v := by
        ext a
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using havg a
      simpa only [hmean, smul_eq_mul] using
        hg.map_sum_le (fun a _ => hm a) hs (fun a _ => hv' a)
    simp only [localJensen, ite_eq_right hr.ne']
    change (if radius child = 0 then g z else ∑ k, localMass child z k * g (localVertex child k)) ≤ env z
    rcases hchild.eq_or_lt with hzero | hrChild
    · simpa only [localJensen, ← hzero, ite_true] using henv z hz (fun a => (hlc a).trans (hcz a))
    · obtain ⟨hm, hs, hv, havg⟩ := decompose hc hz hcz hrChild
      rw [ite_eq_right hrChild.ne']
      calc
        _ ≤ ∑ k, localMass child z k * env (localVertex child k) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (hm k)
          exact henv _ (hv k) fun a => (hlc a).trans (by
            unfold localVertex
            split <;> linarith)
        _ = env z := by
          unfold env
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          simp only [← mul_assoc, ← Finset.sum_mul]
          congr 1
          change (∑ k, localMass child z k * ((localVertex child k a - lo a) / radius lo)) =
            (z a - lo a) / radius lo
          simp_rw [← mul_div_assoc, mul_sub]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, havg, ← Finset.sum_mul, hs, one_mul]

theorem budgeted_pruning_options (cells : ℕ → Cell) (B H root : ℕ) :
    budgetOptions cells B H root = capped B (pruningOptions cells H root) := by
  classical
  have hcap (X Y : Set (ℕ × ℝ)) :
      capped B (Set.image2 pairSum (capped B X) (capped B Y)) =
        capped B (Set.image2 pairSum X Y) := by
    ext x
    constructor
    · rintro ⟨⟨a, ⟨ha, _⟩, b, ⟨hb, _⟩, rfl⟩, hx⟩
      exact ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
    · rintro ⟨⟨a, ha, b, hb, rfl⟩, hx⟩
      change a.1 + b.1 ≤ B at hx
      exact ⟨⟨a, ⟨ha, by omega⟩, b, ⟨hb, by omega⟩, rfl⟩, hx⟩
  have hfold (L : List (Set (ℕ × ℝ))) (X : Set (ℕ × ℝ)) :
      (L.map (capped B)).foldl (fun a b => capped B (Set.image2 pairSum a b)) (capped B X) =
        capped B (L.foldl (Set.image2 pairSum) X) := by
    induction L generalizing X with
    | nil => rfl
    | cons Y L ih =>
        simpa only [List.map_cons, List.foldl_cons, hcap] using ih (Set.image2 pairSum X Y)
  have hbase : capped B ({(0, 0)} : Set (ℕ × ℝ)) = {(0, 0)} := by
    ext x
    simp +contextual [capped]
  have hunion (X Y : Set (ℕ × ℝ)) : capped B (X ∪ Y) = capped B X ∪ capped B Y := by
    ext x
    exact or_and_right
  induction H generalizing root with
  | zero => rfl
  | succ H ih =>
      simp only [budgetOptions, pruningOptions]
      have hm : List.map (budgetOptions cells B H) (cells root).children =
          List.map (capped B) (List.map (pruningOptions cells H) (cells root).children) := by
        rw [List.map_map]
        congr 1
        exact funext ih
      split
      · rfl
      · rw [hm, hunion,
          ← hfold _ ({(0, 0)} : Set (ℕ × ℝ)), hbase]

theorem local_occupied_cell_bound {A I : Type} [Fintype A] [Fintype I] [Nonempty I]
    (p : I → A → ℝ) (hp : ∀ i, simplex (p i)) (i : I)
    (width : ℝ) (_hw : 0 ≤ width)
    (hspan : ∀ i j a, |p i a - p j a| ≤ width) :
    localJensen dotSquare (lowerPoint p) (p i) - dotSquare (p i) ≤
      ((Fintype.card A : ℝ) * width)^2 := by
  have hle (a : A) : lowerPoint p a ≤ p i a := lower_le p i a
  have hwidth (a : A) : p i a - lowerPoint p a ≤ width := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    exact le_lower a fun k => sub_le_comm.mp ((abs_le.mp (hspan i k a)).2)
  have hr : 0 ≤ radius (lowerPoint p) := by
    rw [← sum_offset (hp i)]
    exact Finset.sum_nonneg fun a _ => sub_nonneg.mpr (hle a)
  have hcard : radius (lowerPoint p) ≤ (Fintype.card A : ℝ) * width := by
    rw [← sum_offset (hp i)]
    simpa using Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hwidth a)
  have hsq := pow_le_pow_left₀ hr hcard 2
  have hd : 0 ≤ dotSquare (fun a => p i a - lowerPoint p a) :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [quadratic_gap p hp i]
  linarith

private noncomputable def chord (g : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  g a + (x - a) * ((g b - g a) / (b - a))

private theorem chord_left (g : ℝ → ℝ) (a b : ℝ) : chord g a b a = g a := by
  simp [chord]

private theorem chord_right (g : ℝ → ℝ) {a b : ℝ} (hab : a < b) :
    chord g a b b = g b := by
  unfold chord
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

private theorem chord_coefficients (g : ℝ → ℝ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    chord g a b x = (b-x)/(b-a)*g a + (x-a)/(b-a)*g b := by
  unfold chord
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

private theorem gap_eq_chord (g : ℝ → ℝ) {a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) : chordGap g a b x = chord g a b x - g x := by
  rw [chordGap, ite_eq_left ⟨hab, hax, hxb⟩, chord_coefficients g hab]
  ring

private theorem convex_le_chord {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    g x ≤ chord g a b x := by
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hd : 0 < b-a := sub_pos.mpr hab
  have hsum : u + v = 1 := by dsimp [u, v]; field_simp [hd.ne']; ring
  have hx : u • a + v • b = x := by dsimp [u, v, smul_eq_mul]; field_simp [hd.ne']; ring
  have hh := hg.2 (show a ∈ Set.Icc 0 1 from ⟨ha, hab.le.trans hb⟩)
    (show b ∈ Set.Icc 0 1 from ⟨ha.trans hab.le, hb⟩)
    (show 0 ≤ u from div_nonneg (sub_nonneg.mpr hxb) hd.le)
    (show 0 ≤ v from div_nonneg (sub_nonneg.mpr hax) hd.le) hsum
  rw [hx] at hh
  simpa only [chord_coefficients g hab, smul_eq_mul] using hh

private theorem chord_interpolate (g : ℝ → ℝ) (a b : ℝ) {u v : ℝ} (huv : u < v) (x : ℝ) :
    chord g a b x = (v-x)/(v-u) * chord g a b u + (x-u)/(v-u) * chord g a b v := by
  unfold chord
  field_simp [sub_ne_zero.mpr huv.ne']
  ring

private theorem chord_extend_right {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    {a b d x : ℝ} (ha : 0 ≤ a) (hd : d ≤ 1) (hab : a < b) (hbd : b ≤ d)
    (hax : a ≤ x) (_hxb : x ≤ b) : chord g a b x ≤ chord g a d x := by
  have had := hab.trans_le hbd
  rw [chord_coefficients g hab, chord_interpolate g a d hab x, chord_left]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (convex_le_chord hg ha hd had hab.le hbd)
      (div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le))) _

private theorem chord_extend_left {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    {a c b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hac : a ≤ c) (hcb : c < b)
    (_hcx : c ≤ x) (hxb : x ≤ b) : chord g c b x ≤ chord g a b x := by
  have hab := hac.trans_lt hcb
  rw [chord_coefficients g hcb, chord_interpolate g a b hcb x, chord_right g hab]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (convex_le_chord hg ha hb hab hac hcb.le)
      (div_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hcb.le))) _

private theorem gap_nonneg {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (x : ℝ) : 0 ≤ chordGap g a b x := by
  by_cases h : a < b ∧ a ≤ x ∧ x ≤ b
  · rw [gap_eq_chord g h.1 h.2.1 h.2.2]
    exact sub_nonneg.mpr (convex_le_chord hg ha hb h.1 h.2.1 h.2.2)
  · rw [chordGap, ite_eq_right h]

private theorem gap_extend_right {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    {a b d : ℝ} (ha : 0 ≤ a) (hd : d ≤ 1) (hbd : b ≤ d) (x : ℝ) :
    chordGap g a b x ≤ chordGap g a d x := by
  by_cases h : a < b ∧ a ≤ x ∧ x ≤ b
  · rw [gap_eq_chord g h.1 h.2.1 h.2.2, gap_eq_chord g (h.1.trans_le hbd) h.2.1 (h.2.2.trans hbd)]
    exact sub_le_sub_right (chord_extend_right hg ha hd h.1 hbd h.2.1 h.2.2) _
  · rw [chordGap, ite_eq_right h]
    exact gap_nonneg hg ha hd x

private theorem gap_extend_left {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    {a c b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hac : a ≤ c) (x : ℝ) :
    chordGap g c b x ≤ chordGap g a b x := by
  by_cases h : c < b ∧ c ≤ x ∧ x ≤ b
  · rw [gap_eq_chord g h.1 h.2.1 h.2.2, gap_eq_chord g (hac.trans_lt h.1) (hac.trans h.2.1) h.2.2]
    exact sub_le_sub_right (chord_extend_left hg ha hb hac h.1 h.2.1 h.2.2) _
  · rw [chordGap, ite_eq_right h]
    exact gap_nonneg hg ha hb x

private theorem chord_gap_monge {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    {a c b d : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (hbd : b ≤ d) (hd : d ≤ 1) (x : ℝ) :
    chordGap g a b x + chordGap g c d x ≤ chordGap g a d x + chordGap g c b x := by
  rcases lt_or_ge x c with hxc | hcx
  · simpa [chordGap, not_le.mpr hxc] using gap_extend_right hg ha hd hbd x
  rcases le_or_gt x b with hxb | hbx
  · rcases hac.eq_or_lt with rfl | hac
    · linarith
    rcases hbd.eq_or_lt with rfl | hbd
    · linarith
    have hab := hac.trans_le hcb
    have hcd := hcb.trans_lt hbd
    have had := hab.trans hbd
    have hax := hac.le.trans hcx
    have hxd := hxb.trans hbd.le
    rcases hcb.eq_or_lt with rfl | hcb
    · have hx := le_antisymm hxb hcx
      subst x
      rw [gap_eq_chord g hab hac.le le_rfl, gap_eq_chord g hcd le_rfl hbd.le,
        chord_left, chord_right g hab]
      simpa [chordGap] using gap_nonneg hg ha hd c
    · rw [gap_eq_chord g hab hax hxb, gap_eq_chord g hcd hcx hxd,
        gap_eq_chord g had hax hxd, gap_eq_chord g hcb hcx hxb]
      have hleft : chord g a b c ≤ chord g a d c :=
        chord_extend_right hg ha hd hab hbd.le hac.le hcb.le
      have hright : chord g c d b ≤ chord g a d b :=
        chord_extend_left hg ha hd hac.le hcd hcb.le hbd.le
      have hc : chord g a b c + chord g c d c ≤ chord g a d c + chord g c b c := by
        rw [chord_left g c d, chord_left g c b]
        linarith
      have hh : chord g a b b + chord g c d b ≤ chord g a d b + chord g c b b := by
        rw [chord_right g hab, chord_right g hcb]
        linarith
      have hd' : 0 ≤ b-c := sub_nonneg.mpr hcb.le
      have hc' := mul_le_mul_of_nonneg_left hc (div_nonneg (sub_nonneg.mpr hxb) hd')
      have hh' := mul_le_mul_of_nonneg_left hh (div_nonneg (sub_nonneg.mpr hcx) hd')
      have hx (u v : ℝ) := chord_interpolate g u v hcb x
      rw [hx a b, hx c d, hx a d, hx c b]
      linarith
  · simpa [chordGap, not_le.mpr hbx] using gap_extend_left hg ha hd hac x

theorem chord_cost_monge {I : Type} [Fintype I]
    (g : ℝ → ℝ) (hg : ConvexOn ℝ (Set.Icc 0 1) g)
    (p w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a a' b b' : ℝ) (ha : 0 ≤ a) (haa : a ≤ a') (hab : a' ≤ b)
    (hbb : b ≤ b') (hb : b' ≤ 1) :
    intervalCost g p w a b + intervalCost g p w a' b' ≤
      intervalCost g p w a b' + intervalCost g p w a' b := by
  unfold intervalCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (chord_gap_monge hg ha haa hab hbb hb (p i)) (hw i)

theorem breakpoint_can_be_essential :
    let p : Fin 4 → ℝ := fun i => if i.val = 0 then 0 else if i.val = 1 then 1/4
      else if i.val = 2 then 3/4 else 1
    let w : Fin 4 → ℝ := fun _ => 1/4
    intervalCost absoluteLoss p w 0 (1/2) + intervalCost absoluteLoss p w (1/2) 1 = 0 ∧
      0 < intervalCost absoluteLoss p w 0 (1/4) + intervalCost absoluteLoss p w (1/4) 1 ∧
      0 < intervalCost absoluteLoss p w 0 (3/4) + intervalCost absoluteLoss p w (3/4) 1 := by
  norm_num [intervalCost, Fin.sum_univ_succ, chordGap, absoluteLoss, abs_of_nonneg,
    abs_of_nonpos]

end AdaptiveSurvey
