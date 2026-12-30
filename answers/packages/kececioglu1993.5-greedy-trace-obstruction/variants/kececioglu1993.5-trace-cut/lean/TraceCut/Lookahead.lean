module

public import TraceCut.Windows

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

theorem horizon_candidate {n : ℕ} (B d : ℕ) (l r : Fin n) (live : l.val+d ≤ r.val+1) :
    ∃ f : Fin d → Fin n, (∀ k, (f k).val = l.val+k.val ∧ f k ≤ r ∧
      TakesFirst (greedyAlignment n) (f k) r .left) ∧
      ∑ k, frontCut (fun _ => 1) (B+1) (B+1) (f k) .left = d := by
  let f : Fin d → Fin n := fun k => ⟨l.val+k.val, by omega⟩
  refine ⟨f,?_,?_⟩
  · intro k
    have e : (f k).val = l.val+k.val := rfl
    exact ⟨e,by omega,canonical_step _ _⟩
  simp [cut_left]

theorem small_column {n : ℕ} (B : ℕ) (i : Fin n) (c : FrontChoice)
    (cost : frontCut (fun _ => 1) (B+1) (B+1) i c ≤ B) : c = .left := by
  cases c <;> simp only [cut_left,cut_right,cut_bridge,cut_rightBridge] at cost ⊢ <;> omega

theorem short_score {n H : ℕ} {A : Alignment n} {l r : Fin n}
    (h : InWindow A l r) (e : r.val + 1 ≤ l.val + H) :
    goodsScore (fun _ => 1) A ≤ H := by
  let p := fun i => A.leftRank i = A.rightRank i
  change (∑ i, if p i then 1 else 0) ≤ H
  rw [← card_filter]
  apply le_trans _ (card_range H).le
  apply card_le_card_of_injOn (fun i => i.val - l.val)
  · intro i u
    have b := h i (mem_filter.mp u).2
    exact mem_range.mpr (show i.val-l.val < H by omega)
  intro i u j v eq
  have b := h i (mem_filter.mp u).2
  have c := h j (mem_filter.mp v).2
  dsimp only at eq
  omega

theorem horizon_bound {n H B : ℕ} {A : Alignment n} {l r : Fin n} (pos : 0 < H)
    (run : HorizonWalk H B A l r) (li : l ≤ r) (g : InWindow A l r) :
    goodsScore (fun _ => 1) A ≤ H := by
  induction run with
  | stop e => exact short_score g e
  | @first l r c s m _ ih =>
    by_cases e : r.val + 1 ≤ l.val + H
    · exact short_score g e
    have k := small_column B l c m
    subst c
    let i : Fin n := ⟨l.val+1,by omega⟩
    have q : i.val = l.val+1 := rfl
    apply ih rfl i q (by omega) (by omega)
    intro j h
    have v := g j h
    have t : j ≠ l := by rintro rfl; exact (first_separates s li).ne h
    omega
  | @last l r c s m _ ih =>
    by_cases e : r.val + 1 ≤ l.val + H
    · exact short_score g e
    have k := small_column B r.rev c m
    subst c
    let i : Fin n := ⟨r.val-1,by omega⟩
    have q : i.val = r.val-1 := rfl
    apply ih rfl i (by omega) (by omega) (by omega)
    intro j h
    have v := g j h
    have t : j ≠ r := by rintro rfl; exact (last_separates s li).ne h
    omega

theorem horizon_run {n : ℕ} (H B : ℕ) (hb : 0 < B) (l r : Fin n) :
    HorizonWalk H B (greedyAlignment n) l r := by
  refine .first (canonical_step _ _) ?_ ?_
  · rw [cut_left]; exact hb
  intro _ i e _
  exact horizon_run H B hb i r
termination_by n - l.val
decreasing_by omega

theorem horizon_cost {n : ℕ} (hn : 0 < n) (H B : ℕ) (pos : 0 < H) (low : H ≤ B) :
    IsGreatest {r | ∃ A : Alignment n, HorizonPolicy H B A ∧
      score (fun _ => 1) (B+1) (B+1) A = r} (2*(B+1)) := by
  constructor
  · refine ⟨greedyAlignment n, fun l r _ _ => horizon_run H B (by omega) l r, ?_⟩
    rw [greedy_score]
    omega
  rintro _ ⟨A,m,rfl⟩
  let l : Fin n := ⟨0,hn⟩
  let r : Fin n := ⟨n-1,by omega⟩
  have ll : l.val = 0 := rfl
  have rr : r.val = n-1 := rfl
  have h := horizon_bound pos (m l r ll (by omega)) (by omega) (by intro i _; omega)
  unfold score
  split_ifs with x y
  · rw [both_anchors_zero_goods _ A x y]
    omega
  all_goals omega

theorem horizon_gap (K H B : ℕ) (pos : 0 < H) (low : H ≤ B)
    (A : Alignment (K*(2*(B+1))+1)) (h : HorizonPolicy H B A) :
    K * score (fun _ => 1) (B+1) (B+1) A <
      optimumFormula (fun _ : Fin (K*(2*(B+1))+1) => 1) (B+1) (B+1) := by
  have q := (horizon_cost (n := K*(2*(B+1))+1) (by omega) H B pos low).2 ⟨A,h,rfl⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left K q)
  apply lt_of_lt_of_le _ (le_max_right _ _)
  rw [unit_total]
  omega

end

end TraceCut
