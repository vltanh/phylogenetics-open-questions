module
public import OrderlySplits.Score
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {a b c d : α} {w : Finset α → ℝ}

theorem support_type (p : partition4 A B C D)
    (i : a ∈ A) (j : b ∈ B) (k : c ∈ C) (l : d ∈ D)
    (h : delta (cut (A ∪ B) + cut (A ∪ C)) = weighted F w)
    (n : ∀ U ∈ F, 0 ≤ w U) (m : U ∈ F) (r : 0 < w U)
    (f : (b ∈ U ↔ c ∈ U) ∧ ¬(a ∈ U ↔ b ∈ U)) (miss : ¬hasSide F A) :
    hasSide F (A ∪ D) ∧ (a ∈ U ↔ d ∈ U) := by
  have same (x y : α) (t : x ∈ A ↔ y ∈ A) (u : x ∈ B ↔ y ∈ B)
      (v : x ∈ C ↔ y ∈ C) : (x ∈ U ↔ y ∈ U) :=
    constant_on h n m r (by simp only [mem_union,t,u]) (by simp only [mem_union,t,v])
  have row (x) :
      (x ∈ A → (x ∈ U ↔ a ∈ U)) ∧ (x ∈ B → (x ∈ U ↔ b ∈ U)) ∧
      (x ∈ C → (x ∈ U ↔ c ∈ U)) ∧ (x ∈ D → (x ∈ U ↔ d ∈ U)) := by
    have hx := parts p x
    have ha := parts p a
    have hb := parts p b
    have hc := parts p c
    have hd := parts p d
    exact ⟨fun _ => same x a (by grind) (by grind) (by grind),
      fun _ => same x b (by grind) (by grind) (by grind),
      fun _ => same x c (by grind) (by grind) (by grind),
      fun _ => same x d (by grind) (by grind) (by grind)⟩
  have claim (T : Finset α) (q : ∀ x, (x ∈ U ↔ a ∈ U) ↔ x ∈ T) : hasSide F T := by
    apply column_side m
    apply cut_eq_iff.mpr
    by_cases w : a ∈ U
    · left;ext x;simpa [w] using q x
    right;ext x;have t := q x;rw [mem_compl];tauto
  by_cases z : a ∈ U ↔ d ∈ U
  · refine ⟨claim _ ?_,z⟩
    intro x
    have := row x
    have t := parts p x
    rw [mem_union]
    grind
  exfalso
  apply miss
  apply claim
  intro x
  have := row x
  have t := parts p x
  grind

theorem orderly.closed (o : orderly F) : Closed F := by
  intro A B C D p s t miss
  obtain ⟨a,i⟩ := p.1
  obtain ⟨b,j⟩ := p.2.1
  obtain ⟨c,k⟩ := p.2.2.1
  obtain ⟨d,l⟩ := p.2.2.2.1
  obtain ⟨w,n,h⟩ := o _ (s.cone.add t.cone)
  have x := fork_total p i j k
  have y := fork_total (part_flip p) j i l
  rw [union_comm B A,← part_compl (part_swap p),cut_compl] at y
  rw [h,fork_sum] at x y
  have sup (U) (m : U ∈ F) (z : w U ≠ 0) (f : (b ∈ U ↔ c ∈ U) ∧ ¬(a ∈ U ↔ b ∈ U)) :=
    support_type p i j k l h n m (lt_of_le_of_ne (n U m) z.symm) f miss
  constructor
  · by_contra e
    have u : (∑ U ∈ F, w U * fork (cut U) a b c) = 0 := by
      apply sum_eq_zero
      intro U m
      by_cases z : w U = 0
      · rw [z,zero_mul]
      rw [fork_cut,ite_eq_right (fun f => e (sup U m z f).1),mul_zero]
    have g := card_pos.mpr p.1
    have b := card_pos.mpr p.2.2.2.1
    exact (show (0:ℝ) < 2 * (↑(A.card * D.card) : ℝ) by positivity).ne (u.symm.trans x)
  have e : 2 * (↑(A.card * D.card) : ℝ) ≤ 2 * (↑(B.card * C.card) : ℝ) := by
    rw [← x,← y]
    apply sum_le_sum
    intro U m
    by_cases z : w U = 0
    · simp [z]
    apply mul_le_mul_of_nonneg_left _ (n U m)
    rw [fork_cut,fork_cut]
    split
    next f =>
      have u := (sup U m z f).2
      rw [ite_eq_left (by tauto : (a ∈ U ↔ d ∈ U) ∧ ¬(b ∈ U ↔ a ∈ U))]
    next => split <;> norm_num
  exact_mod_cast le_of_mul_le_mul_left e (by norm_num : (0:ℝ)<2)

theorem Closed.heavy (o : Closed F) (p : partition4 A B C D)
    (s : hasSide F (A ∪ B)) (t : hasSide F (A ∪ C))
    (h : B.card * C.card < A.card * D.card) : hasSide F A := by
  by_contra n
  exact h.not_ge (o p s t n).2

theorem Closed.ratio (o : Closed F) (p : partition4 A B C D)
    (s : hasSide F (A ∪ B)) (t : hasSide F (A ∪ C))
    (h : ¬hasSide F A) : A.card ≤ B.card := by
  obtain ⟨u,a⟩ := o p s t h
  have b := (o (part_turn p) s u h).2
  apply le_of_mul_le_mul_right _ (show 0 < C.card + D.card from
    Nat.add_pos_left (card_pos.mpr p.2.2.1) _)
  rw [mul_add,mul_add,add_comm (B.card * C.card)]
  exact add_le_add b a

end OrderlySplits
