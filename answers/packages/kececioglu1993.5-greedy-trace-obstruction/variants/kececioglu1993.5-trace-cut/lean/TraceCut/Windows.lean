module

public import TraceCut.GridDefs
public import TraceCut.Greedy
public import TraceCut.Structure

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

theorem structural_certificate (n : ℕ) :
    PairwiseCompatible n ∧
    (∀ v : Vertex n, (neighbors v).card ≤ 2) ∧
    (∀ e : Edge n, (neighbors (endpoints e).1).card = 1) := by
  exact ⟨pairwise_compatible n, max_degree_two,every_edge_has_leaf⟩

theorem first_separates {n : ℕ} {A : Alignment n} {l r : Fin n} (s : TakesFirst A l r .left)
    (e : l ≤ r) : A.leftRank l < A.rightRank l := by
  have f := ((s (.left l)).mp (by simp [frontColumn])).2
  by_contra! k
  have m : Vertex.right l ∈ frontColumn l .left := by
    refine (s _).mpr ⟨e,?_⟩
    exact fun v g => le_trans k (f v g)
  simp [frontColumn] at m

theorem last_separates {n : ℕ} {A : Alignment n} {l r : Fin n} (s : TakesLast A l r .left)
    (e : l ≤ r) : A.leftRank r < A.rightRank r := by
  have f := ((s (.right r)).mp (by simp [backColumn])).2
  by_contra! k
  have m : Vertex.left r ∈ backColumn r .left := by
    refine (s _).mpr ⟨e,?_⟩
    exact fun v g => le_trans (f v g) k
  simp [backColumn] at m

theorem walk_separates {n : ℕ} {p : Fin n → ℕ} {a b : ℕ} {A : Alignment n}
    {l r : Fin n} (h : SmallGoods p a b) (w : CutWalk p a b A l r)
    (k : Fin n) (lt : l ≤ k) (gt : k ≤ r) : A.leftRank k < A.rightRank k := by
  induction w with
  | @first l r c s m _ ih =>
    have e := (minimum_column_unique p a b l (h l).1 (h l).2 c).mp m
    subst c
    by_cases q : l = k
    · subst l
      exact first_separates s gt
    let i : Fin n := ⟨l.val+1,by omega⟩
    have eq : i.val = l.val+1 := rfl
    exact ih rfl i eq (by omega) (by omega) gt
  | @last l r c s m _ ih =>
    have g := reversed_weights_small p a b h
    have e := (minimum_column_unique _ _ _ r.rev (g r.rev).1 (g r.rev).2 c).mp m
    subst c
    by_cases q : k = r
    · subst k
      exact last_separates s lt
    let j : Fin n := ⟨r.val-1,by omega⟩
    have eq : j.val = r.val-1 := rfl
    exact ih rfl j (by omega) (by omega) lt (by omega)

theorem walk_bound {n : ℕ} {p : Fin n → ℕ} {a b : ℕ} {A : Alignment n}
    (h : SmallGoods p a b) (w : CutWindows p a b A) : score p a b A ≤ a + b := by
  have e : goodsScore p A = 0 := by
    apply sum_eq_zero
    intro i _
    have := i.isLt
    let l : Fin n := ⟨0,by omega⟩
    let r : Fin n := ⟨n-1,by omega⟩
    have ll : l.val = 0 := rfl
    have rr : r.val = n-1 := rfl
    have f := w l r ll (by omega)
    exact ite_eq_right (walk_separates h f i (by omega) (by omega)).ne
  unfold score
  rw [e]
  split_ifs <;> omega

theorem canonical_step {n : ℕ} (l r : Fin n) :
    TakesFirst (greedyAlignment n) l r .left := by
  have f (u) (g : held l r u) : l.val ≤ rank (greedyAlignment n) u := by
    cases u <;> simp [rank,greedyAlignment,held] at g ⊢ <;> omega
  intro v
  simp only [frontColumn,mem_singleton]
  constructor
  · rintro rfl
    exact ⟨le_rfl,f⟩
  rintro ⟨g,p⟩
  have q : rank (greedyAlignment n) v ≤ l.val := p (.left l) le_rfl
  cases v <;> simp [rank,greedyAlignment,held] at g q ⊢ <;> omega

theorem canonical_walk {n : ℕ} {p : Fin n → ℕ} {a b : ℕ}
    (h : SmallGoods p a b) (l r : Fin n) : CutWalk p a b (greedyAlignment n) l r := by
  refine .first (canonical_step l r)
    ((minimum_column_unique p a b l (h l).1 (h l).2 _).mpr rfl) ?_
  intro _ i e _
  exact canonical_walk h i r
termination_by n - l.val
decreasing_by omega

theorem adaptive_anchor_cost {n : ℕ} (p : Fin n → ℕ) (a b : ℕ) (h : SmallGoods p a b) :
    IsGreatest {r | ∃ A : Alignment n, CutWindows p a b A ∧ score p a b A = r}
      (a+b) := by
  constructor
  · exact ⟨greedyAlignment n,fun l r _ _ => canonical_walk h l r,greedy_score _ _ _⟩
  rintro _ ⟨A,f,rfl⟩
  exact walk_bound h f

theorem adaptive_anchor_gap (K : ℕ) (A : Alignment (4*K+1))
    (h : CutWindows (fun _ => 1) 2 2 A) :
    K * score (fun _ => 1) 2 2 A < optimumFormula (fun _ : Fin (4*K+1) => 1) 2 2 := by
  apply lt_of_le_of_lt _ (no_constant_factor K)
  rw [unit_greedy_score]
  exact Nat.mul_le_mul_left K (walk_bound (unit_goods_small _) h)

end

end TraceCut
