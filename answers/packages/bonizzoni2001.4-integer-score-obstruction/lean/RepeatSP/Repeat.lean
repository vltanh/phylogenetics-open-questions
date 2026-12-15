module
public import RepeatSP.Charge
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

lemma cutMap {w : Word} {n : ℕ} (r : Row w n) :
    ∃ f : ℕ → ℕ, (∀ x, x ≤ w.len → f x ≤ n ∧ r.p (f x) = x) ∧
      ∀ x y, x ≤ y → y ≤ w.len → f x ≤ f y := by
  have aux (x : ℕ) := cut r (min_le_right x w.len)
  choose f spec using aux
  have h (x : ℕ) (hx : x ≤ w.len) : f x ≤ n ∧ r.p (f x) = x := by
    simpa only [min_eq_left hx] using spec x
  refine ⟨f,h,?_⟩
  intro x y xy hy
  rcases xy.eq_or_lt with e|e
  · rw [e]
  have l := h x (xy.trans hy)
  exact (before r l.1 (b := f y) (by rw [l.2,(h y hy).2];exact e)).le

lemma ends {T : Tags} {w u : Word} (P : Packed T w u) (j : ℕ) (hj : j ≤ T.copies) :
    P.start j + span T ≤ u.len := by
  have later : ∀ i, j ≤ i → i ≤ T.copies → P.start j ≤ P.start i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i _ ih =>
      intro h
      have m := ih (by omega)
      rw [P.next _ h]
      omega
  have l := later T.copies hj le_rfl
  have := P.last
  omega

theorem repeatLower {I : Type} [Fintype I] {w u : I → Word} {T : Tags}
    (d : Cost) (metric : GuardMetric d) (P : ∀ i, Packed T (w i) (u i))
    (x : I) (v : ℕ) (opt : floorCost d w v) (q : 2*v ≤ T.q) :
    floorCost d u (T.copies * v) := by
  intro n A
  obtain ⟨f,hf,hmono⟩ := cutMap (A x)
  let a := fun j => f ((P x).start j)
  let b := fun j => f ((P x).start j + span T)
  let g := price d A
  have endLe (j : ℕ) (hj : j ≤ T.copies) : b j ≤ n := (hf _ (ends (P x) j hj)).1
  have piece (j : ℕ) (hj : j ≤ T.copies) :
      ∃ l r, a j ≤ l ∧ l ≤ r ∧ r ≤ b j ∧
        (aligned P A j l r ∨ T.q ≤ bill g l r) := by
    have e := ends (P x) j hj
    exact witness d metric P A x j _ _ hj (hmono _ _ (Nat.le_add_right _ _) e)
      (endLe j hj) (hf _ (by omega)).2 (hf _ e).2
  have chargeTo (j : ℕ) (hj : j ≤ T.copies) :
      ∃ l r, l ≤ r ∧ r ≤ b j ∧ (aligned P A j l r ∨ T.q ≤ bill g l r) ∧
        2*(j*v) + bill g l r ≤ 2*bill g 0 r := by
    induction j with
    | zero =>
      obtain ⟨l,r,_,lr,rb,ok⟩ := piece 0 hj
      exact ⟨l,r,lr,rb,ok,by rw [Nat.zero_mul];have := subBill g (Nat.zero_le l) (le_refl r); omega⟩
    | succ j ih =>
      obtain ⟨l,r,lr,rb,h,pr⟩ := ih (by omega)
      obtain ⟨c,e,ac,ce,eb,h'⟩ := piece (j+1) hj
      have join : b j ≤ a (j+1) :=
        hmono _ _ (by rw [(P x).next j hj];omega)
          (by have := ends (P x) _ hj;omega)
      have rc := rb.trans (join.trans ac)
      have cost : 2*v ≤ bill g l r + 2*bill g r c + bill g c e :=
        charge d metric P A v opt q j hj l r c e rc (ce.trans (eb.trans (endLe _ hj))) h h'
      refine ⟨c,e,ce,eb,h',?_⟩
      have one := splitBill g (Nat.zero_le r) rc
      have two := splitBill g (Nat.zero_le c) ce
      rw [Nat.succ_mul j v]
      omega
  obtain ⟨l,r,_,rb,_,cost⟩ := chargeTo T.copies le_rfl
  have p : bill g 0 r ≤ total d A := by
    have h := subBill g (le_refl 0) (rb.trans (endLe _ le_rfl))
    simpa only [bill,Nat.Ico_zero_eq_range,total,g,price] using h
  omega

end RepeatSP
