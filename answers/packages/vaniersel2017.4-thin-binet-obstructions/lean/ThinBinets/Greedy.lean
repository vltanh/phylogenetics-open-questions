module

public import ThinBinets.Variance
public import ThinBinets.Blocks

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {F C : Type} [Field F] [Fintype F] [Fintype C] [Nonempty C]

omit [Field F] [Fintype C] [Nonempty C] in
theorem before_eq (w : Reward F) (p : Plan C) (idx : F → ℕ) {a b : F → C}
    {x : F} (h : ∀ y, idx y < idx x → a y = b y) (c : C) :
    before w p idx a x c = before w p idx b x c := by
  apply sum_congr rfl
  intro y _
  by_cases l : idx y < idx x
  · simp [l,h y l]
  simp [l]

/-- `lem:greedy` Choosing a best response at each step produces a full assignment. -/
theorem greedy_exists (w : Reward F) (p : Plan C) (idx : F → ℕ) (I : Finset F)
    (u : F × F) (guess : F → C) : ∃ a, Greedy w p idx I u guess a := by
  let A := approxChoice w p idx I u guess
  have aux (S : Finset F) : ∃ a : F → C, ∀ x ∈ S, ∀ c, A a x c ≤ A a x (a x) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with e|ne
      · exact ⟨guess, by simp [e]⟩
      obtain ⟨x,hx,top⟩ := S.exists_max_image idx ne
      obtain ⟨a,ha⟩ := ih (S.erase x) (erase_ssubset hx)
      obtain ⟨d,_,best⟩ := univ.exists_max_image (A a x) univ_nonempty
      let b := update a x d
      refine ⟨b,?_⟩
      intro y hy c
      have eq (i : C) : A b y i = A a y i := by
        unfold A approxChoice
        rw [before_eq w p idx (b:=a) (a:=b) (x:=y) (fun z l => ?_) i]
        exact update_of_ne (fun e => by subst z; exact (not_lt_of_ge (top y hy) l)) _ _
      rw [eq,eq]
      by_cases e : y = x
      · subst y
        simpa [b] using best c (mem_univ c)
      simp only [b,update_of_ne e]
      exact ha _ (mem_erase.mpr ⟨e,hy⟩) _
  obtain ⟨a,ha⟩ := aux univ
  exact ⟨a,fun x => ha x (mem_univ x)⟩

omit [Field F] [Fintype C] [Nonempty C] in
/-- `lem:telescoping` The loss is the sum of the local changes against the reference suffix. -/
theorem telescope (w : Reward F) (p : Plan C) {idx : F → ℕ} (inj : Injective idx)
    (a b : F → C) :
    let localPay := fun x c => before w p idx a x c + ∑ y, after w p idx b x c y
    score w (p.pull b) - score w (p.pull a) = ∑ x, (localPay x (b x) - localPay x (a x)) := by
  let term := fun (x y : F) c =>
    (if idx y < idx x then bilateral w p x y c (a y) else 0) + after w p idx b x c y
  let D (x y) := term x y (b x) - term x y (a x)
  let R (x y) := w x y (p.call (b x) (b y)) - w x y (p.call (a x) (a y))
  have eq (x y) : D x y + D y x = R x y + R y x := by
    rcases lt_trichotomy (idx x) (idx y) with h|h|h
    · simp only [D,R,term,after,bilateral,h,not_lt_of_ge h.le,ite_true,ite_false]
      ring
    · obtain rfl := inj h
      simp [D,R,term,after,self_call]
    · simp only [D,R,term,after,bilateral,h,not_lt_of_ge h.le,ite_true,ite_false]
      ring
  have sum := sum_congr (s₁:=univ) rfl (fun x _ => sum_congr (s₁:=univ) rfl fun y _ => eq x y)
  simp only [sum_add_distrib] at sum
  rw [sum_comm (f:=fun x y => D y x),sum_comm (f:=fun x y => R y x)] at sum
  have final : ∑ x, ∑ y, D x y = ∑ x, ∑ y, R x y := by linarith
  dsimp only
  simpa only [D,R,term,sum_sub_distrib,sum_add_distrib,score,before,plan_pull] using final.symm

omit [Nonempty C] in
/-- `thm:menu` The best sampled candidate competes with every assignment to each fixed template. -/
theorem template_bound {w : Reward F} (hw : Bounded w) {idx : F → ℕ} (inj : Injective idx)
    {I : Finset F} {δ : ℝ} (pd : 0 < δ) (big : 4 ≤ I.card * δ^2)
    {t : Plan F} (winner : Wins w C idx I t)
    (p : Plan C) (b : F → C) :
    score w (p.pull b) ≤ score w t + 2 * FieldSize C * FieldSize F ^ 2 * δ := by
  let g (r : F × C) := after w p idx b r.1 r.2
  have bound (r : F × C) (x : F) : 0 ≤ g r x ∧ g r x ≤ 2 := by
    unfold g after bilateral
    split
    · have a := hw r.1 x (p.call r.2 (b x))
      have d := hw x r.1 (p.call (b x) r.2)
      constructor <;> linarith
    norm_num
  obtain ⟨u,hu⟩ := joint_sample pd big g bound
  obtain ⟨a,greedy,won⟩ := winner p u b
  let L := fun x c => before w p idx a x c + ∑ y, after w p idx b x c y
  let Q := approxChoice w p idx I u b a
  let D (x : F) (c : C) := deviation I u (g (x,c))
  have localBound (x : F) (c : C) : |Q x c - L x c| ≤ ∑ d, D x d := by
    have e : |Q x c - L x c| = D x c := by
      simp [Q,L,approxChoice,D,deviation,g]
    rw [e]
    exact single_le_sum (f:=D x) (fun _ _ => abs_nonneg _) (mem_univ c)
  have point (x : F) : L x (b x) - L x (a x) ≤ 2 * ∑ d, D x d := by
    have l : Q x (b x) ≤ Q x (a x) := greedy x _
    linarith [(abs_sub_le_iff.mp (localBound x (a x))).1,
      (abs_sub_le_iff.mp (localBound x (b x))).2]
  have row := sum_le_sum (s:=univ) (fun x _ => point x)
  rw [← mul_sum] at row
  have grid : ∑ x, ∑ c, D x c ≤ FieldSize (F × C) * (FieldSize F * δ) := by
    rw [Fintype.sum_prod_type] at hu
    exact hu
  have ce : FieldSize (F × C) = FieldSize F * FieldSize C := by simp [FieldSize]
  rw [ce] at grid
  have exactStep : score w (p.pull b) - score w (p.pull a) ≤
      2 * (∑ x, ∑ c, D x c) := (telescope w p inj a b).trans_le row
  linarith

omit [Fintype C] [Nonempty C] in
/-- `thm:dense` Board coarsening and the affine sample give an additive approximation to the full optimum. -/
theorem dense_bound {k : ℕ} (hk : 0 < k) {w : Reward F} (hw : Bounded w)
    {idx : F → ℕ} (inj : Injective idx) {I : Finset F} {δ : ℝ}
    (pd : 0 < δ) (big : 4 ≤ I.card * δ^2)
    {t : Plan F} (winner : Wins w (Board k) idx I t) (r : Plan F) :
    score w r ≤ score w t + (2 / (k:ℝ) + 2 * (k:ℝ)^2 * δ) * FieldSize F ^ 2 := by
  obtain ⟨p,b,h⟩ := grid_approx hw hk r
  have x := template_bound hw inj pd big winner p b
  have e : FieldSize (Board k) = (k:ℝ)^2 := by simp [FieldSize,Board,pow_two]
  have d : loss F k = FieldSize F ^ 2 / (k:ℝ) := rfl
  rw [d] at h
  rw [e] at x
  rw [div_eq_mul_inv] at h ⊢
  linarith

end
end ThinBinets
