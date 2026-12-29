module
public import Growth.Lower
public import Growth.SpineArithmetic
import Mathlib.Tactic

/-! # Counts of words along a spine

Read the word from the root toward the terminal tree. Prepending a position
resets the number of words beginning in each of its available letters.
-/
@[expose] public section
namespace LeafGrowth.Spine
open Finset
open SpineArithmetic

/-- The three allowed shapes of branches attached to the spine. -/
def Allowed (js : List Tree) : Prop := ∀ j ∈ js, j = L ∨ j = C ∨ j = G

private theorem deckL : deck L = {0} := rfl
private theorem deckC : deck C = {0, 1} := by
  ext a
  simp [C, deck, mem_merge, show fork 0 0 = 1 by decide, L]
  tauto
private theorem zeroG : 0 ∈ deck G := leaf_mem G
private theorem oneG : 1 ∈ deck G := by decide +kernel
private theorem alphabet_card : (deck G).card = 9 := by decide +kernel

private def otherLetters : Finset ℕ := (deck G) \ {0, 1}
private theorem zero_other : 0 ∉ otherLetters := by simp [otherLetters]
private theorem one_other : 1 ∉ otherLetters := by simp [otherLetters]

private theorem alphabet :
    deck G = insert 0 (insert 1 otherLetters) := by
  ext a
  by_cases ha : a = 0
  · subst a
    simp [zeroG]
  by_cases hb : a = 1
  · subst a
    simp [oneG]
  simp [otherLetters, ha, hb]

private theorem other_card : otherLetters.card = 7 := by
  have h := alphabet_card
  rw [alphabet, card_insert_of_notMem (by simp [zero_other]),
    card_insert_of_notMem one_other] at h
  omega

private theorem allowed_cons {j : Tree} {js : List Tree}
    (hj : j = L ∨ j = C ∨ j = G) (hs : Allowed js) : Allowed (j::js) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | h
  · exact hj
  · exact hs _ h

private theorem allowed_append {xs ys : List Tree} (hx : Allowed xs) (hy : Allowed ys) :
    Allowed (xs ++ ys) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (hx j) (hy j)

private theorem alphabet_contains {j : Tree} (h : j = L ∨ j = C ∨ j = G) :
    deck j ⊆ deck G := by
  rcases h with rfl | rfl | rfl
  · simpa [deckL] using zeroG
  · rw [deckC, insert_subset_iff, singleton_subset_iff]
    exact ⟨zeroG, oneG⟩
  · exact Subset.rfl

theorem empty_word (js : List Tree) : [] ∈ words js := by
  induction js with
  | nil => simp [words]
  | cons j js ih => exact mem_union_left _ ih

private theorem tail_word (js : List Tree) {a : ℕ} {w : List ℕ} (h : a::w ∈ words js) :
    w ∈ words js := by
  induction js with
  | nil => simp [words] at h
  | cons j js ih =>
    rcases mem_union.mp h with old | new
    · exact mem_union_left _ (ih old)
    · obtain ⟨⟨b, v⟩, hv, he⟩ := mem_image.mp new
      have hvw : v = w := (List.cons.inj he).2
      subst v
      exact mem_union_left _ (mem_product.mp hv).2

private theorem head_letter {js : List Tree} (h : Allowed js) {a : ℕ} {w : List ℕ}
    (hw : a::w ∈ words js) : a ∈ deck G := by
  induction js with
  | nil => simp [words] at hw
  | cons j js ih =>
    rcases mem_union.mp hw with old | new
    · exact ih (fun u hu => h u (List.mem_cons_of_mem j hu)) old
    · obtain ⟨⟨b, v⟩, hv, he⟩ := mem_image.mp new
      have hba : b = a := (List.cons.inj he).1
      exact hba ▸ alphabet_contains (h j (List.mem_cons_self ..)) (mem_product.mp hv).1

private def starts (a : ℕ) (js : List Tree) : ℕ :=
  ((words js).filter (fun w => w.head? = some a)).card

private theorem starts_cons (j : Tree) (js : List Tree) (a : ℕ) :
    starts a (j::js) = if a ∈ deck j then (words js).card else starts a js := by
  let prepend : List ℕ ↪ List ℕ := ⟨List.cons a, fun _ _ h => (List.cons.inj h).2⟩
  unfold starts
  split_ifs with ha
  · suffices h : (words (j::js)).filter (fun w => w.head? = some a) = (words js).map prepend by
      rw [h, card_map]
    ext v
    cases v with
    | nil => simp [prepend]
    | cons b w =>
      simp only [mem_filter, List.head?_cons, Option.some.injEq, mem_map]
      constructor
      · rintro ⟨hv, hba⟩
        subst b
        rcases mem_union.mp hv with old | new
        · exact ⟨w, tail_word js old, rfl⟩
        · obtain ⟨⟨b, u⟩, hu, he⟩ := mem_image.mp new
          exact ⟨u, (mem_product.mp hu).2, congrArg (List.cons a) (List.cons.inj he).2⟩
      · rintro ⟨u, hu, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact ⟨mem_union_right _ (mem_image.mpr ⟨(a,u), mem_product.mpr ⟨ha,hu⟩, rfl⟩), rfl⟩
  · congr 1
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨hv, hvhead⟩
      refine ⟨?_, hvhead⟩
      rcases mem_union.mp hv with old | new
      · exact old
      · obtain ⟨⟨b, u⟩, hu, rfl⟩ := mem_image.mp new
        simp only [List.head?_cons, Option.some.injEq] at hvhead
        exact False.elim (ha (hvhead ▸ (mem_product.mp hu).1))
    · exact fun ⟨hv, hh⟩ => ⟨mem_union_left _ hv, hh⟩

private theorem word_total {js : List Tree} (h : Allowed js) :
    (words js).card = 1 + ∑ a ∈ deck G, starts a js := by
  have hhead (w : List ℕ) (hw : w ∈ words js) :
      w.head? ∈ insert none ((deck G).image some) := by
    cases w with
    | nil => simp
    | cons a w => simp [head_letter h hw]
  have e := card_eq_sum_card_fiberwise hhead
  rw [sum_insert (by simp)] at e
  have hempty : (words js).filter (fun w => w.head? = none) = {[]} := by
    ext w
    cases w with
    | nil => simp [empty_word]
    | cons a w => simp
  rw [hempty, card_singleton, sum_image (fun _ _ _ _ eq => Option.some.inj eq)] at e
  exact e

private def Uniform (js : List Tree) (v : ℕ) : Prop :=
  ∀ a ∈ deck G, starts a js = v

private def UniformOthers (js : List Tree) (v : ℕ) : Prop :=
  ∀ a ∈ otherLetters, starts a js = v

private theorem uniform_other {js : List Tree} {v : ℕ} (h : Uniform js v) :
    UniformOthers js v := fun a ha => h a (mem_sdiff.mp ha).1

private theorem total_with_others {js : List Tree} {v : ℕ}
    (h : Allowed js) (hv : UniformOthers js v) :
    (words js).card = (1+7*v) + starts 0 js + starts 1 js := by
  rw [word_total h, alphabet, sum_insert (by simp [zero_other]), sum_insert one_other]
  rw [sum_congr rfl hv, sum_const, other_card, nsmul_eq_mul]
  omega

private theorem uniformG (js : List Tree) : Uniform (G::js) (words js).card := by
  intro a ha
  simp [starts_cons, ha]

/-- A gap consists of runs of leaves separated by pairs. -/
inductive Gap where
  | run (length : ℕ)
  | pair (length : ℕ) (rest : Gap)

def Gap.trees : Gap → List Tree
  | .run r => List.replicate r L
  | .pair r rest => List.replicate r L ++ C :: rest.trees

def Gap.cost : Gap → ℕ
  | .run r => r
  | .pair r rest => r + 2 + rest.cost

def Gap.product : Gap → ℕ
  | .run r => r + 2
  | .pair r rest => (r + 2) * rest.product

private theorem leaf_run_ok (r : ℕ) : Allowed (List.replicate r L) := by
  intro j hj
  exact .inl (List.eq_of_mem_replicate hj)

private theorem gap_ok (g : Gap) : Allowed g.trees := by
  induction g with
  | run r => exact leaf_run_ok r
  | pair r g ih => exact allowed_append (leaf_run_ok r) (allowed_cons (.inr (.inl rfl)) ih)

private theorem gap_cost (g : Gap) : (g.trees.map leaves).sum = g.cost := by
  have hl (r : ℕ) : ((List.replicate r L).map leaves).sum = r := by
    simp [List.map_replicate, L, leaves]
  induction g with
  | run r => exact hl r
  | pair r g ih => simp [Gap.trees, Gap.cost, ih, C, leaves, L, Nat.add_assoc]

private theorem product_bound (g : Gap) : g.product ≤ maxProduct g.cost := by
  induction g with
  | run r => exact part_le r
  | pair r g ih =>
    exact (Nat.mul_le_mul_left _ ih).trans
      (by simpa [Gap.cost, Nat.add_comm] using insert_part (r+2) g.cost (by omega))

/-- Start with one of the first three gaps, then insert a part of size three
as often as needed. This attains the product bound at every cost. -/
theorem gap_product_max (k : ℕ) : ∃ g : Gap, g.cost = k ∧ g.product = maxProduct k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 3
    · refine ⟨.run k, rfl, ?_⟩
      interval_cases k <;> rfl
    obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
    obtain ⟨g, hg, hp⟩ := ih j (by omega)
    exact ⟨.pair 1 g, by simp [Gap.cost, hg, Nat.add_comm], by simp [Gap.product, hp, maxProduct]⟩

private theorem product_rate {p : ℝ} (hp : 3/2 ≤ p) (g : Gap) :
    (g.product : ℝ) ≤ p^(g.cost+2) := by
  have hp0 : 0 < p := by linarith
  induction g with
  | run r => simpa [Gap.product, Gap.cost] using part_rate hp (d:=r+2) (by omega)
  | pair r g ih =>
    have hr := part_rate hp (d:=r+2) (by omega)
    simp only [Gap.product, Gap.cost, Nat.cast_mul, Nat.add_assoc, pow_add]
    have h := mul_le_mul hr ih (by positivity) (by positivity)
    simpa [pow_add, mul_assoc] using h

private theorem other_ne {a : ℕ} (ha : a ∈ otherLetters) : a ≠ 0 ∧ a ≠ 1 := by
  exact ⟨fun e => zero_other (e ▸ ha), fun e => one_other (e ▸ ha)⟩

private theorem leaf_run_starts (r : ℕ) (js : List Tree) {a : ℕ} (ha : a ≠ 0) :
    starts a (List.replicate r L ++ js) = starts a js := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [List.replicate_succ, starts_cons, deckL, ha, ih]

private theorem gap_other (g : Gap) (js : List Tree) {v : ℕ} (h : UniformOthers js v) :
    UniformOthers (g.trees ++ js) v := by
  intro a ha
  obtain ⟨h0, h1⟩ := other_ne ha
  induction g with
  | run r => simpa [Gap.trees, leaf_run_starts r js h0] using h a ha
  | pair r g ih =>
    simp [Gap.trees, leaf_run_starts r _ h0, starts_cons, deckC, h0, h1, ih]

private theorem run_left (r : ℕ) {js : List Tree} {v : ℕ}
    (h : Allowed js) (hv : UniformOthers js v) :
    starts 0 (List.replicate r L ++ js) + (1+7*v) =
      starts 0 js + (1+7*v) + r*(starts 1 js + (1+7*v)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let ys := List.replicate r L ++ js
    have hys : Allowed ys := allowed_append (leaf_run_ok r) h
    have hy : UniformOthers ys v := gap_other (.run r) js hv
    have h1 : starts 1 ys = starts 1 js := leaf_run_starts r js (by decide)
    simp only [List.replicate_succ, List.cons_append, starts_cons, deckL, mem_singleton_self, ite_true]
    change (words ys).card + (1+7*v) = _
    rw [total_with_others hys hy, h1]
    change starts 0 ys + (1+7*v) = _ at ih
    rw [Nat.add_mul r 1, Nat.one_mul]
    omega

private theorem run_total (r : ℕ) {js : List Tree} {v : ℕ}
    (h : Allowed js) (hv : UniformOthers js v) (he : starts 0 js = starts 1 js) :
    (words (List.replicate r L ++ js)).card + (1+7*v) =
      (r+2)*(starts 1 js + (1+7*v)) := by
  have h0 := run_left r h hv
  have h1 : starts 1 (List.replicate r L ++ js) = starts 1 js :=
    leaf_run_starts r js (by decide)
  have hf := total_with_others (allowed_append (leaf_run_ok r) h) (gap_other (.run r) js hv)
  change (words (List.replicate r L ++ js)).card =
    1+7*v + starts 0 (List.replicate r L ++ js) + starts 1 (List.replicate r L ++ js) at hf
  rw [hf, h1, Nat.add_mul]
  omega

private theorem gap_total (g : Gap) {js : List Tree} {v : ℕ}
    (h : Allowed js) (hv : Uniform js v) :
    (words (g.trees ++ js)).card + (1+7*v) = g.product*(1+8*v) := by
  induction g with
  | run r =>
    have h0 := hv 0 zeroG
    have h1 := hv 1 oneG
    have e := run_total r h (uniform_other hv) (h0.trans h1.symm)
    rw [h1] at e
    simpa [Gap.trees, Gap.product, show v + (1+7*v) = 1+8*v by omega] using e
  | pair r g ih =>
    let ys := g.trees ++ js
    have hy : Allowed ys := allowed_append (gap_ok g) h
    have hyv := gap_other g js (uniform_other hv)
    have hc (a : ℕ) (ha : a ∈ deck C) : starts a (C::ys) = (words ys).card := by
      simp [starts_cons, ha]
    have hcv : UniformOthers (C::ys) v := by
      intro a ha
      obtain ⟨h0,h1⟩ := other_ne ha
      simpa [starts_cons, deckC, h0, h1] using hyv a ha
    have e := run_total r (allowed_cons (.inr (.inl rfl)) hy) hcv
      ((hc 0 (by simp [deckC])).trans (hc 1 (by simp [deckC])).symm)
    rw [hc 1 (by simp [deckC])] at e
    change (words ys).card + (1+7*v) = _ at ih
    rw [ih] at e
    simpa [Gap.trees, List.append_assoc, Gap.product, Nat.mul_assoc, ys] using e

/-- A string of completed gaps, with its leading six-leaf branch. -/
inductive Completed where
  | empty
  | step (gap : Gap) (rest : Completed)

def Completed.trees : Completed → List Tree
  | .empty => []
  | .step g rest => G :: (g.trees ++ rest.trees)

private theorem completed_ok (s : Completed) : Allowed s.trees := by
  induction s with
  | empty => simp [Allowed, Completed.trees]
  | step g s ih => exact allowed_cons (.inr (.inr rfl)) (allowed_append (gap_ok g) ih)

private def Gap.prependLeaf : Gap → Gap
  | .run r => .run (r+1)
  | .pair r g => .pair (r+1) g

private theorem prepend_leaf (g : Gap) : g.prependLeaf.trees = L :: g.trees := by
  cases g <;> simp [Gap.prependLeaf, Gap.trees, List.replicate_succ]

private theorem decompose {js : List Tree} (h : Allowed js) :
    ∃ (g : Gap) (s : Completed), js = g.trees ++ s.trees := by
  induction js with
  | nil => exact ⟨.run 0, .empty, rfl⟩
  | cons j js ih =>
    obtain ⟨g, s, e⟩ := ih (fun a ha => h a (List.mem_cons_of_mem j ha))
    rcases h j (List.mem_cons_self ..) with rfl | rfl | rfl
    · exact ⟨g.prependLeaf, s, by rw [prepend_leaf, List.cons_append, ← e]⟩
    · exact ⟨.pair 0 g, s, by simp [Gap.trees, ← e]⟩
    · exact ⟨.run 0, .step g s, by simp [Gap.trees, Completed.trees, ← e]⟩

private theorem completed_rate {p : ℝ} (hp : 0 < p) (hten : p^10 = 65) (s : Completed) :
    ∃ v : ℕ, Uniform s.trees v ∧ (1+8*(v:ℝ)) ≤ p^((s.trees.map leaves).sum) := by
  induction s with
  | empty => exact ⟨0, by simp [Uniform, Completed.trees, starts, words], by simp [Completed.trees]⟩
  | step g s ih =>
    obtain ⟨v,hv,hbound⟩ := ih
    let ys := g.trees ++ s.trees
    let v' := (words ys).card
    refine ⟨v', uniformG ys, ?_⟩
    have hgap := congrArg (fun n : ℕ => (n : ℝ)) (gap_total g (completed_ok s) hv)
    push_cast at hgap
    change (v':ℝ) + (1+7*(v:ℝ)) = _ at hgap
    have e : 1+8*(v':ℝ) = (8*(g.product:ℝ)-7)*(1+8*(v:ℝ)) := by linarith
    have hproduct : (g.product : ℝ) ≤ maxProduct g.cost := by exact_mod_cast product_bound g
    have hm : 8*(g.product:ℝ)-7 ≤ p^(g.cost+6) := by
      have ht := multiplier_rate hp hten g.cost
      rw [multiplier_cast] at ht
      linarith
    have hsz : ((Completed.step g s).trees.map leaves).sum =
        g.cost+6 + (s.trees.map leaves).sum := by
      simp [Completed.trees, gap_cost, show leaves G = 6 by decide]
      omega
    rw [hsz, pow_add, e]
    exact mul_le_mul hm hbound (by positivity) (by positivity)

/-- For any order of the three allowed side branches, the word count has the
claimed exponential upper bound. This uses the run decomposition and six
arithmetic base cases. -/
theorem word_rate {p : ℝ} (hp : 0 < p) (hten : p^10 = 65) {js : List Tree} (h : Allowed js) :
    ((words js).card : ℝ) ≤ p^((js.map leaves).sum+2) := by
  obtain ⟨g,s,rfl⟩ := decompose h
  obtain ⟨v,hv,hbound⟩ := completed_rate hp hten s
  have e := congrArg (fun n : ℕ => (n:ℝ)) (gap_total g (completed_ok s) hv)
  push_cast at e
  calc
    _ ≤ (g.product:ℝ)*(1+8*(v:ℝ)) := by linarith
    _ ≤ p^(g.cost+2)*p^((s.trees.map leaves).sum) :=
      mul_le_mul (product_rate (rate_lower hp hten) g) hbound (by positivity) (by positivity)
    _ = _ := by simp [List.map_append, List.sum_append, gap_cost, ← pow_add, Nat.add_right_comm]

end LeafGrowth.Spine
