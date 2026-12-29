module

public import WickedForests.Defs

set_option autoImplicit false

@[expose] public section

namespace WickedForests.Comb

/-- Exact adjacent-exchange identity after clearing denominators. The high
weight is p+d, the low weight is p, and the common denominator is p+d+r. -/
theorem Proofs.exchange (p d r a : Nat) (tail : Nat → Nat) :
    step (p+d) r (step p (r+d) tail) a =
    step p (r+d) (step (p+d) r tail) a + (p+d+r)*d*tail (a+3) := by
  simp only [step, Nat.add_assoc, Nat.reduceAdd]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  ac_rfl

theorem Proofs.score_positive (tail : Nat → Nat) (ht : ∀ a, 0 < tail a)
    (slots : List (Nat × Nat)) (weights : ∀ z ∈ slots, 0 < z.1) :
    ∀ a, 0 < score tail slots a := by
  induction slots with
  | nil => exact ht
  | cons z zs ih =>
    intro a
    have hp := weights z (by simp)
    have hf := ih (fun x hx => weights x (by simp [hx])) (a+1)
    exact Nat.add_pos_left (Nat.mul_pos hp hf) _

theorem Proofs.prefix_strict (slots : List (Nat × Nat))
    (weights : ∀ z ∈ slots, 0 < z.1) (f g : Nat → Nat) (h : ∀ a, f a < g a) :
    ∀ a, score f slots a < score g slots a := by
  induction slots with
  | nil => exact h
  | cons z zs ih =>
    intro a
    have hh := ih (fun x hx => weights x (by simp [hx]))
    have strict := Nat.mul_lt_mul_of_pos_left (hh (a+1)) (weights z (by simp))
    have weak := Nat.mul_le_mul_left (z.2*a) (Nat.le_of_lt (hh (a+2)))
    exact Nat.add_lt_add_of_lt_of_le strict weak

theorem Proofs.exchange_in_comb (pre post : List (Nat × Nat))
    (hp : ∀ z ∈ pre, 0 < z.1) (hs : ∀ z ∈ post, 0 < z.1)
    (tail : Nat → Nat) (ht : ∀ a, 0 < tail a)
    (p d r : Nat) (hd : 0 < d) (a : Nat) :
    score (step p (r+d) (step (p+d) r (score tail post))) pre a <
    score (step (p+d) r (step p (r+d) (score tail post))) pre a := by
  apply Proofs.prefix_strict _ hp
  intro x
  rw [Proofs.exchange]
  have htotal : 0 < p+d+r := by omega
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos htotal hd)
    (Proofs.score_positive tail ht post hs (x+3)))

theorem Proofs.bottom_symmetry (p q r s : Nat) (f : Nat → Nat) :
    base p q (step r s f) = base r s (step p q f) := by
  simp only [base, step, Nat.reduceAdd, Nat.mul_one, Nat.mul_add]
  ac_rfl

/-- Componentwise two-rival obstructions survive nonnegative linear mixing.
Natural weights suffice for rational mixtures after clearing denominators. -/
theorem Proofs.weighted_obstruction (rows : List (Nat × Nat × Nat × Nat))
    (blocked : ∀ z ∈ rows, z.2.1 + z.2.2.1 ≤ 2*z.2.2.2) :
    ((rows.map fun z => z.1*z.2.1).sum + (rows.map fun z => z.1*z.2.2.1).sum)
    ≤ 2*(rows.map fun z => z.1*z.2.2.2).sum := by
  induction rows with
  | nil => decide
  | cons z zs ih =>
    have here := Nat.mul_le_mul_left z.1 (blocked z (by simp))
    have rest := ih (fun x hx => blocked x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add] at *
    have heq : z.1 * (2*z.2.2.2) = 2*(z.1*z.2.2.2) := by ac_rfl
    omega

private theorem eval_pos (b : Nat) (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (xs : List Nat) (hp : ∀ p ∈ xs, 0 < p) : ∀ a, 0 < eval b f xs a := by
  induction xs with
  | nil => exact hf
  | cons p ps ih =>
    intro a
    exact Nat.add_pos_left (Nat.mul_pos (hp p (by simp))
      (ih (fun u hu => hp u (by simp [hu])) (a+1))) _

private theorem step_mono (p q a : Nat) {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) :
    step p q f a ≤ step p q g a :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (Nat.mul_le_mul_left _ (h _))

private theorem step_strict {p : Nat} (q a : Nat) (hp : 0 < p)
    {f g : Nat → Nat} (h : ∀ x, f x < g x) : step p q f a < step p q g a :=
  Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (h _) hp)
    (Nat.mul_le_mul_left _ (Nat.le_of_lt (h _)))

private theorem swap_lt {b x y : Nat} (hxy : x < y) (hy : y ≤ b)
    (f : Nat → Nat) (hf : ∀ i, 0 < f i) (a : Nat) :
    step x (b-x) (step y (b-y) f) a < step y (b-y) (step x (b-x) f) a := by
  have h := Proofs.exchange x (y-x) (b-y) a f
  have e₁ : x+(y-x) = y := by omega
  have e₂ : b-y+(y-x) = b-x := by omega
  rw [e₁, e₂] at h
  rw [h]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (hf _))

private theorem move_left (b x : Nat) (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (pre post : List Nat) (bounded : ∀ z ∈ pre, x < z ∧ z ≤ b)
    (positive : ∀ z ∈ post, 0 < z) :
    ∀ a, eval b f (x::(pre++post)) a ≤ eval b f (pre++x::post) a ∧
      (pre ≠ [] → eval b f (x::(pre++post)) a < eval b f (pre++x::post) a) := by
  induction pre with
  | nil => simp [eval]
  | cons y ys ih =>
    intro a
    have hy := bounded y (by simp)
    have hh := ih (fun z hz => bounded z (by simp [hz]))
    have htail : ∀ z ∈ ys++post, 0 < z := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · have := (bounded z (by simp [h])).1
        omega
      · exact positive _ h
    have first := swap_lt hy.1 hy.2 (eval b f (ys++post)) (eval_pos _ _ hf _ htail) a
    have second := step_mono y (b-y) a (fun z => (hh z).1)
    have both := Nat.lt_of_lt_of_le first second
    exact ⟨Nat.le_of_lt both, fun _ => both⟩

/-- For any permutation of distinct rational slot probabilities, clearing
denominators makes the increasing order the unique minimum of the odd-comb
topology score. The terminal weights may be any positive integers. -/
theorem Proofs.sorted_unique_min {b : Nat} (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (xs ys : List Nat) (order : xs.Pairwise (· < ·)) (perm : xs.Perm ys)
    (valid : ∀ x ∈ xs, 0 < x ∧ x ≤ b) :
    xs = ys ∨ ∀ a, eval b f xs a < eval b f ys a := by
  induction xs generalizing ys with
  | nil =>
    left
    have := perm.length_eq
    cases ys <;> simp_all
  | cons x xs ih =>
    have hx := valid x (by simp)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (perm.mem_iff.mp (by simp : x ∈ x::xs))
    have pt : xs.Perm (pre++post) := (perm.trans List.perm_middle).cons_inv
    have good : ∀ z ∈ xs, 0 < z ∧ z ≤ b := fun z hz => valid z (by simp [hz])
    have hpre : ∀ z ∈ pre, x < z ∧ z ≤ b := by
      intro z hz
      have hz' := pt.mem_iff.mpr (List.mem_append_left _ hz)
      exact ⟨(List.pairwise_cons.mp order).1 _ hz', (good _ hz').2⟩
    have hpost : ∀ z ∈ post, 0 < z := fun z hz =>
      (good z (pt.mem_iff.mpr (List.mem_append_right _ hz))).1
    have moving := move_left b x f hf pre post hpre hpost
    rcases ih (pre++post) (List.pairwise_cons.mp order).2 pt good with same | lower
    · by_cases empty : pre = []
      · left; simp_all
      · right; subst xs; exact fun a => (moving a).2 empty
    · right
      intro a
      exact Nat.lt_of_lt_of_le (step_strict (b-x) a hx.1 lower) (moving a).1

private theorem base_strict {p : Nat} (q : Nat) (hp : 0 < p)
    {f g : Nat → Nat} (h : ∀ i, f i < g i) : base p q f < base p q g :=
  Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (h 1) hp)
    (Nat.mul_le_mul_left _ (Nat.le_of_lt (h 2)))

/-- The sorted order minimizes the even score uniquely up to the
transposition of the bottom cherries. -/
theorem Proofs.sorted_even_min {b : Nat} (f : Nat → Nat) (hf : ∀ a, 0 < f a)
    (xs ys : List Nat) (order : xs.Pairwise (· < ·)) (perm : xs.Perm ys)
    (valid : ∀ x ∈ xs, 0 < x ∧ x ≤ b) :
    sameBottom xs ys ∨ evenScore b f xs < evenScore b f ys := by
  cases xs with
  | nil =>
    left
    have := perm.length_eq
    cases ys <;> simp_all [sameBottom]
  | cons x xs =>
    have hx := valid x (by simp)
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (perm.mem_iff.mp (by simp : x ∈ x::xs))
    have pt : xs.Perm (pre++post) := (perm.trans List.perm_middle).cons_inv
    have good : ∀ z ∈ xs, 0 < z ∧ z ≤ b := fun z hz => valid z (by simp [hz])
    have hpre : ∀ z ∈ pre, x < z ∧ z ≤ b := by
      intro z hz
      have hz' := pt.mem_iff.mpr (List.mem_append_left _ hz)
      exact ⟨(List.pairwise_cons.mp order).1 _ hz', (good _ hz').2⟩
    have hpost : ∀ z ∈ post, 0 < z := fun z hz =>
      (good z (pt.mem_iff.mpr (List.mem_append_right _ hz))).1
    have tail := Proofs.sorted_unique_min (b:=b) f hf xs (pre++post)
      (List.pairwise_cons.mp order).2 pt good
    cases pre with
    | nil =>
      simp only [List.nil_append] at *
      rcases tail with eq | lt
      · left
        subst post
        cases xs <;> simp [sameBottom]
      · exact Or.inr (base_strict _ hx.1 lt)
    | cons y ys =>
      have hy := hpre y (by simp)
      have yp : 0 < y := Nat.lt_trans hx.1 hy.1
      have mid : evenScore b f (x::((y::ys)++post)) =
          base y (b-y) (eval b f (x::(ys++post))) := by
        simp only [List.cons_append,evenScore,eval,Proofs.bottom_symmetry]
      have final : evenScore b f (x::((y::ys)++post)) ≤
          evenScore b f ((y::ys)++x::post) ∧
          (ys ≠ [] → evenScore b f (x::((y::ys)++post)) <
            evenScore b f ((y::ys)++x::post)) := by
        rw [mid]
        have move := move_left b x f hf ys post (fun z hz => hpre z (by simp [hz])) hpost
        exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ (move 1).1)
            (Nat.mul_le_mul_left _ (move 2).1),
          fun ne => base_strict _ yp (fun a => (move a).2 ne)⟩
      rcases tail with eq | lt
      · subst xs
        by_cases h : ys = []
        · left
          subst ys
          simp [sameBottom]
        · exact Or.inr (final.2 h)
      · exact Or.inr (Nat.lt_of_lt_of_le (base_strict _ hx.1 lt) final.1)

theorem Proofs.same_bottom_score {b : Nat} (f : Nat → Nat)
    (xs ys : List Nat) (same : sameBottom xs ys) :
    evenScore b f xs = evenScore b f ys := by
  cases xs with
  | nil => simp [sameBottom] at same; rw [same]
  | cons x xs =>
    cases xs with
    | nil => simp [sameBottom] at same; rw [same]
    | cons y xs =>
      cases ys with
      | nil => simp [sameBottom] at same
      | cons a ys =>
        cases ys with
        | nil => simp [sameBottom] at same
        | cons c ys =>
          obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := same
          · rfl
          · exact Proofs.bottom_symmetry _ _ _ _ _

end WickedForests.Comb
