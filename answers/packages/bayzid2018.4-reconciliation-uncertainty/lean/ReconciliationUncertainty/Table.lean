module

public import ReconciliationUncertainty.TableDefs
public import ReconciliationUncertainty.Evidence

@[expose] public noncomputable section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree Finset

private lemma pairSum {α : Type} [DecidableEq α] (p : Finset α → Finset α → ℝ)
    (xs ys : List (Tree α)) (A B : Finset α)
    (left : ∀ x ∈ xs, support x = A) (right : ∀ y ∈ ys, support y = B) :
    ((treePairs xs ys).map (splitProduct p)).sum =
      p A B * (xs.map (splitProduct p)).sum * (ys.map (splitProduct p)).sum := by
  induction xs with
  | nil => simp [treePairs]
  | cons x xs ih =>
    have first : ((ys.map (node x)).map (splitProduct p)).sum =
        p A B * splitProduct p x * (ys.map (splitProduct p)).sum := by
      rw [List.map_map, ← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      simp only [Function.comp_apply, splitProduct, localSplits, List.map_cons,
        List.map_append, List.prod_cons, List.prod_append, left x List.mem_cons_self,
        right y hy, mul_assoc]
    have rest := ih (fun t ht => left t (List.mem_cons_of_mem _ ht))
    simp only [treePairs, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at rest ⊢
    rw [first, rest]
    ring

private lemma total {α ι : Type} [DecidableEq ι] (xs : Finset ι)
    (part : ι → List (Tree α)) (f : Tree α → ℝ) :
    ((xs.toList.flatMap part).map f).sum = ∑ e ∈ xs, ((part e).map f).sum := by
  have h := List.sum_toFinset (fun e => ((part e).map f).sum) xs.nodup_toList
  rw [Finset.toList_toFinset] at h
  rw [h]
  generalize xs.toList = l
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem table_law {α : Type} [DecidableEq α] (R : Finset α → Prop)
    (rows : Finset α → Finset (Finset α × Finset α))
    (p : Finset α → Finset α → ℝ)
    (ne : ∀ C, R C → C.Nonempty)
    (parts : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C,
      R e.1 ∧ R e.2 ∧ e.1 ⊂ C ∧ e.2 ⊂ C ∧ Disjoint e.1 e.2 ∧ e.1 ∪ e.2 = C)
    (nn : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C, 0 ≤ p e.1 e.2)
    (norm : ∀ C, R C → 1 < C.card → (∑ e ∈ rows C, p e.1 e.2) = 1)
    (C : Finset α) (h : R C) (k : ℕ) (enough : C.card ≤ k) :
    let trees := expandTable rows k C
    (∀ G ∈ trees, (leaves G).Nodup ∧ support G = C ∧
      0 ≤ splitProduct p G ∧ ∀ U ∈ clades G, R U) ∧
    (trees.map (splitProduct p)).sum = 1 := by
  have hc := card_pos.mpr (ne C h)
  induction k generalizing C with
  | zero => omega
  | succ k ih =>
    dsimp only
    rw [expandTable]
    split
    next hs =>
      obtain ⟨x, rfl⟩ := card_eq_one.mp hs
      simp [support, leaves, splitProduct, localSplits, clades, h]
    next hs =>
      have big : 1 < C.card := by omega
      have kids (e) (he : e ∈ rows C) :=
        let q := parts C h big e he
        And.intro (ih e.1 q.1 (by have := card_lt_card q.2.2.1; omega) (card_pos.mpr (ne e.1 q.1)))
          (ih e.2 q.2.1 (by have := card_lt_card q.2.2.2.1; omega) (card_pos.mpr (ne e.2 q.2.1)))
      constructor
      · intro G hg
        obtain ⟨e, he, hg⟩ := List.mem_flatMap.mp hg
        have em := mem_toList.mp he
        obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hg
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
        obtain ⟨xn, xs, xp, xr⟩ := (kids e em).1.1 x hx
        obtain ⟨yn, ys, yp, yr⟩ := (kids e em).2.1 y hy
        obtain ⟨_, _, _, _, sep, eq⟩ := parts C h big e em
        have cover : support x ∪ support y = C := by rw [xs, ys, eq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← xs, ← ys] at sep
          simpa [leaves, support, List.nodup_append, disjoint_iff_ne] using And.intro xn (And.intro yn sep)
        · simpa [support, leaves] using cover
        · have eqp : splitProduct p (node x y) =
              p e.1 e.2 * (splitProduct p x * splitProduct p y) := by
            simp [splitProduct, localSplits, xs, ys]
          rw [eqp]
          exact mul_nonneg (nn C h big e em) (mul_nonneg xp yp)
        · intro U hu
          have hc' : U = C ∨ U ∈ clades x ∨ U ∈ clades y := by
            rw [← cover]
            simp only [clades, localSplits, leaves, List.map_append, List.map_cons,
              List.mem_append, List.mem_cons] at hu ⊢
            tauto
          rcases hc' with rfl | l | r
          · exact h
          · exact xr U l
          · exact yr U r
      · rw [total, ← norm C h big]
        apply sum_congr rfl
        intro e he
        obtain ⟨⟨l, lm⟩, ⟨r, rm⟩⟩ := kids e he
        rw [pairSum p _ _ e.1 e.2 (fun x hx => (l x hx).2.1)
          (fun y hy => (r y hy).2.1), lm, rm, mul_one, mul_one]

theorem table_posterior {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (R : Finset α → Prop)
    (rows : Finset α → Finset (Finset α × Finset α))
    (p : Finset α → Finset α → ℝ)
    (ne : ∀ C, R C → C.Nonempty)
    (parts : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C,
      R e.1 ∧ R e.2 ∧ e.1 ⊂ C ∧ e.2 ⊂ C ∧ Disjoint e.1 e.2 ∧ e.1 ∪ e.2 = C)
    (nn : ∀ C, R C → 1 < C.card → ∀ e ∈ rows C, 0 ≤ p e.1 e.2)
    (norm : ∀ C, R C → 1 < C.card → (∑ e ∈ rows C, p e.1 e.2) = 1)
    (I : Finset α → ℝ)
    (leafValue : ∀ x, I {x} = callWeight panel test observed s f {x})
    (inside : ∀ C, R C → 1 < C.card → I C =
      callWeight panel test observed s f C * ∑ e ∈ rows C, p e.1 e.2 * I e.1 * I e.2)
    (L : Finset α) (root : R L) :
    let trees := expandTable rows L.card L
    let q := posteriorSplit p (callWeight panel test observed s f) I
    let P : Law α := trees.map fun G => (splitProduct p G, G)
    let Q : Law α := trees.map fun G => (splitProduct q G, G)
    let likelihood := callLikelihood panel test observed s f
    let mass := avg P likelihood
    (∀ C, R C → 0 < I C) ∧ 0 < mass ∧ mass = absentLikelihood panel observed f * I L ∧
      Q = P.map (fun t => (t.1 * likelihood t.2 / mass, t.2)) ∧
      (∀ t ∈ Q, 0 ≤ t.1) ∧ (Q.map Prod.fst).sum = 1 := by
  have wu := call_weight_positive panel test observed s f sensitivity falsePositive
  have ip (C : Finset α) (rc : R C) : 0 < I C := by
    induction C using Finset.strongInductionOn with
    | _ C ih =>
      by_cases small : C.card = 1
      · obtain ⟨x, rfl⟩ := card_eq_one.mp small
        rw [leafValue]
        exact wu _
      have big : 1 < C.card := by have := card_pos.mpr (ne C rc); omega
      rw [inside C rc big]
      apply mul_pos (wu _)
      have existsPos : ∃ e ∈ rows C, 0 < p e.1 e.2 := by
        by_contra! bad
        have bound := Finset.sum_nonpos bad
        rw [norm C rc big] at bound
        norm_num at bound
      apply Finset.sum_pos'
      · intro e he
        obtain ⟨a,b,l,r,_⟩ := parts C rc big e he
        exact mul_nonneg (mul_nonneg (nn C rc big e he) (ih _ l a).le) (ih _ r b).le
      · obtain ⟨e, he, pos⟩ := existsPos
        obtain ⟨a,b,l,r,_⟩ := parts C rc big e he
        exact ⟨e, he, mul_pos (mul_pos pos (ih _ l a)) (ih _ r b)⟩
  let q := posteriorSplit p (callWeight panel test observed s f) I
  have qsum (C) (h : R C) (big : 1 < C.card) : (∑ e ∈ rows C, q e.1 e.2) = 1 :=
    posterior_normalization p _ I C (rows C)
      (fun e he => (parts C h big e he).2.2.2.2.2) (ip _ h) (inside C h big)
  have qnn (C) (h : R C) (big : 1 < C.card) (e) (he : e ∈ rows C) : 0 ≤ q e.1 e.2 := by
    obtain ⟨a,b,_,_,_,eq⟩ := parts C h big e he
    apply posterior_nonnegative p _ _ _ _ (nn C h big e he) (wu _).le (ip _ a).le (ip _ b).le
    rw [eq]
    exact (ip _ h).le
  obtain ⟨valid, prior⟩ := table_law R rows p ne parts nn norm L root L.card le_rfl
  have post := (table_law R rows q ne parts qnn qsum L root L.card le_rfl).2
  exact ⟨ip, noisy_evidence panel test observed s f sensitivity falsePositive p I
    (expandTable rows L.card L) L (fun G hg => ⟨(valid G hg).1, (valid G hg).2.1⟩)
    leafValue (fun G hg C hc => ip _ ((valid G hg).2.2.2 C hc))
    (fun G hg => (valid G hg).2.2.1) prior post⟩

end ReconciliationUncertainty
