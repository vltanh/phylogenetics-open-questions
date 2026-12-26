import InfinitePrefix.Quartets

noncomputable section

namespace InfinitePrefix
open Law
attribute [local instance] Classical.propDecidable

/-- Concatenation of independent ordered site blocks is the one-step word channel. -/
theorem step_append_expect (p s : ℝ) (u v : Word) (f : Word → ℝ) :
    expect (step p s (u++v)) f =
      expect (step p s u) (fun a => expect (step p s v) (fun b => f (a++b))) := by
  induction u generalizing f with
  | nil => simp [step]
  | cons x xs ih =>
    simp only [List.cons_append, step, expect_bind, expect_map]
    simp_rw [ih]
    apply expect_eq
    apply holds_all; intro a
    apply expect_eq
    apply holds_all; intro b
    apply expect_eq
    apply holds_all; intro c
    rw [List.append_assoc]

/-- The grouped-by-root-site construction uses independent site coins; exchanging the
order of independent draws changes no observable expectation. -/
theorem independent_channel_interchange (d : Law Word) (e : Law Word)
    (f : Word → Word → ℝ) :
    expect d (fun a => expect e (f a)) = expect e (fun b => expect d (fun a => f a b)) :=
  expect_comm d e f

theorem four_good (p s : ℝ) (h m : ℕ) (u v w x : Word)
    (hu : m ≤ u.length) (hv : m ≤ v.length) (hw : m ≤ w.length) (hx : m ≤ x.length) :
    Holds (fourClades p s h u v w x) (Good h m) := by
  apply holds_bind
  apply holds_mono _ (clade_lengths p s h u); intro a ha
  apply holds_bind
  apply holds_mono _ (clade_lengths p s h v); intro b hb
  apply holds_bind
  apply holds_mono _ (clade_lengths p s h w); intro c hc
  apply holds_map
  apply holds_mono _ (clade_lengths p s h x); intro d hd
  intro j i hi
  fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · exact le_trans hu (ha i hi)
  · exact le_trans hv (hb i hi)
  · exact le_trans hw (hc i hi)
  · exact le_trans hx (hd i hi)

theorem family_good (p s : ℝ) (h : ℕ) (twist b : Bool) :
    Holds (family p s h twist b) (Good h 1) := by
  unfold family
  apply holds_bind
  apply holds_mono _ (step_lengths p s [b]); intro u hu
  apply holds_bind
  apply holds_mono _ (step_lengths p s [b]); intro v hv
  apply holds_bind
  apply holds_mono _ (step_lengths p s u); intro a ha
  apply holds_bind
  apply holds_mono _ (step_lengths p s u); intro c hc
  apply holds_bind
  apply holds_mono _ (step_lengths p s v); intro d hd
  apply holds_bind
  apply holds_mono _ (step_lengths p s v); intro e he
  have hu1 : 1 ≤ u.length := by simpa using hu.1
  have hv1 : 1 ≤ v.length := by simpa using hv.1
  cases twist
  · exact four_good p s h 1 a c d e (le_trans hu1 ha.1) (le_trans hu1 hc.1)
      (le_trans hv1 hd.1) (le_trans hv1 he.1)
  · exact four_good p s h 1 a d c e (le_trans hu1 ha.1) (le_trans hv1 hd.1)
      (le_trans hu1 hc.1) (le_trans hv1 he.1)

theorem good_cat (h m k : ℕ) (a b : QuadData) (ha : Good h m a) (hb : Good h k b) :
    Good h (m+k) (catData a b) := by
  intro j i hi
  simpa only [catData, List.length_append] using Nat.add_le_add (ha j i hi) (hb j i hi)

theorem holds_cat_coin (F : Bool → Law QuadData) (D : Law QuadData) (h k : ℕ)
    (hf : ∀ b, Holds (F b) (Good h 1)) (hd : Holds D (Good h k)) :
    Holds (.coin (1/2)
      (bind (F false) fun a => map (catData a) D)
      (bind (F true) fun a => map (catData a) D)) (Good h (k+1)) := by
  have hb (b : Bool) : Holds (bind (F b) fun a => map (catData a) D) (Good h (k+1)) := by
    apply holds_bind
    apply holds_mono _ (hf b); intro a ha
    apply holds_map
    exact holds_mono _ hd (fun b hb => by simpa only [Nat.add_comm] using good_cat h 1 k a b ha hb)
  exact ⟨hb false, hb true⟩

/-- The first k root sites supply every observed prefix of length k. -/
theorem rootLaw_good (p s : ℝ) (h k : ℕ) (twist : Bool) :
    Holds (rootLaw p s h twist k) (Good h k) := by
  induction k with
  | zero => simp [rootLaw, Holds, Good, emptyData]
  | succ k ih =>
    rw [rootLaw]
    exact holds_cat_coin (family p s h twist) (rootLaw p s h twist k) h k
      (family_good p s h twist) ih

@[simp] theorem catData_assoc (a b c : QuadData) :
    catData (catData a b) c = catData a (catData b c) := by
  funext j i
  exact List.append_assoc _ _ _
@[simp] theorem catData_empty_left (a : QuadData) : catData emptyData a = a := by
  funext j i
  rfl
@[simp] theorem catData_empty_right (a : QuadData) : catData a emptyData = a := by
  funext j i
  exact List.append_nil _

/-- Exact decomposition by ancestral origins, for every finite root length. -/
theorem rootLaw_add_expect (p s : ℝ) (h k l : ℕ) (twist : Bool) (f : QuadData → ℝ) :
    expect (rootLaw p s h twist (k+l)) f =
      expect (rootLaw p s h twist k) (fun a =>
        expect (rootLaw p s h twist l) (fun b => f (catData a b))) := by
  induction k generalizing f with
  | zero => simp [rootLaw, expect, catData_empty_left]
  | succ k ih =>
    simp only [Nat.succ_add, rootLaw, expect, expect_bind, expect_map]
    simp_rw [ih, catData_assoc]

/-- This is the finite-cylinder consistency that defines the infinite-root experiment:
no unobserved suffix, leaf length, or alignment information is revealed. -/
theorem prefix_projective_consistency (p s : ℝ) (h k l : ℕ) (twist : Bool)
    (f : Observation → ℝ) :
    expect (rootLaw p s h twist (k+l)) (fun a => f (observe h k a)) =
      expect (rootLaw p s h twist k) (fun a => f (observe h k a)) := by
  rw [rootLaw_add_expect]
  apply expect_eq
  apply holds_mono _ (rootLaw_good p s h k twist)
  intro a ha
  have he : (fun b : QuadData => f (observe h k (catData a b))) =
      (fun _ : QuadData => f (observe h k a)) := by
    funext b
    rw [prefix_absorbs_tail h k a b ha]
  rw [he, expect_const]

/-- Finite necessary prefix budget for any error target below a quarter of the
common-component mass.  This is the source of the polynomial lower bounds. -/
theorem necessary_prefix_budget (p s : ℝ) (h k r : ℕ) (decision : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1)
    (hsmall : max (risk p s h (k+1) false decision) (risk p s h (k+1) true decision) ≤
      overlap p s / 4) :
    1 ≤ 8*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h := by
  have hlow := prefix_testing_bound p s h k r decision hp0 (le_of_lt hp1) hs0 (le_of_lt hs1)
    hdec0 hdec1
  have hc : 0 < overlap p s := by
    unfold overlap quiet
    exact pow_pos (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hp1)) 6
  have hm : overlap p s / 2 * (1-4*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h) ≤
      overlap p s / 4 := le_trans hlow hsmall
  by_contra hn
  have hh : 8*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h < 1 := lt_of_not_ge hn
  nlinarith

end InfinitePrefix
