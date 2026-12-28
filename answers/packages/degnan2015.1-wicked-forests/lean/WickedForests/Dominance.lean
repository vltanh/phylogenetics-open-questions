module

public import WickedForests.Interpolation

set_option autoImplicit false

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology
namespace WickedForests.Grid
variable {σ : Type} [DecidableEq σ]

/-- A positive integer linear form separates bounded exponent vectors. -/
theorem separate (b : ℕ) (s : Finset σ) :
    ∃ w : σ → ℕ, (∀ i, 0 < w i) ∧
      ∀ u v : σ → Fin b, (∑ i ∈ s, w i * (u i).val) = (∑ i ∈ s, w i * (v i).val) →
      ∀ i ∈ s, u i = v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w,pos,sep⟩ := ih
    let B := (∑ i ∈ s, w i * b) + 1
    have bp : 0 < B := Nat.zero_lt_succ _
    let w' := Function.update w a B
    have bound (u : σ → Fin b) : ∑ i ∈ s, w i * (u i).val < B :=
      Nat.lt_succ_of_le (sum_le_sum fun i _ => Nat.mul_le_mul_left _ (u i).isLt.le)
    have eq (u : σ → Fin b) : (∑ i ∈ s, w' i * (u i).val) = ∑ i ∈ s, w i * (u i).val :=
      sum_congr rfl fun i hi => by
        have ne : i ≠ a := fun e => ha (e ▸ hi)
        rw [show w' i = w i from Function.update_of_ne ne ..]
    refine ⟨w', ?_, ?_⟩
    · intro i
      by_cases h : i = a <;> simp [w',h,pos,bp]
    · intro u v e i hi
      rw [sum_insert ha,sum_insert ha,eq,eq,show w' a = B by simp [w']] at e
      have same : u a = v a := by
        apply Fin.ext
        have gap (x y : ℕ) (h : x < y) : B*x + B ≤ B*y := by
          simpa [Nat.mul_succ] using Nat.mul_le_mul_left B h
        have := bound u
        have := bound v
        rcases lt_trichotomy (u a).val (v a).val with h|h|h
        · have := gap _ _ h
          omega
        · exact h
        · have := gap _ _ h
          omega
      rw [same] at e
      rcases mem_insert.mp hi with rfl|hi
      · exact same
      · exact sep u v (Nat.add_left_cancel e) i hi

variable {I : Type} [Fintype I]

omit [DecidableEq σ] in
private theorem leading (c : I → ℤ) (r m : I → ℕ)
    (exists_ne : ∃ i, c i ≠ 0)
    (unique : ∀ i j, r i = r j → m i = m j → i = j) :
    ∃ i, c i ≠ 0 ∧ ∀ j, j ≠ i → c j ≠ 0 →
      r i < r j ∨ (r i = r j ∧ m i < m j) := by
  classical
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using exists_ne
  obtain ⟨a,ha,hr⟩ := exists_min_image s r hs
  let t := s.filter fun i => r i = r a
  have ht : t.Nonempty := ⟨a,by simp [t,ha]⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image t m ht
  have ⟨his,ri⟩ := mem_filter.mp hi
  refine ⟨i,(mem_filter.mp his).2, ?_⟩
  intro j hji hj
  have js : j ∈ s := by simp [s,hj]
  rcases (hr j js).lt_or_eq with lt|eq
  · exact Or.inl (ri.trans_lt lt)
  · have le := hm j (mem_filter.mpr ⟨js,eq.symm⟩)
    exact Or.inr ⟨ri.trans eq,le.lt_of_ne (fun h => hji (unique _ _ (ri.trans eq) h).symm)⟩

/-- A positive value at a prescribed gradient cannot lie in the gap
between the perturbation scale and the inverse coefficient bound. -/
theorem dominance (c : I → ℤ) (r m : I → ℕ) {L b : ℕ}
    (exists_ne : ∃ i, c i ≠ 0)
    (unique : ∀ i j, r i = r j → m i = m j → i = j)
    (weight : ∀ i, |c i| ≤ (L:ℤ)) (deg : ∀ i, m i ≤ b)
    {t y : ℝ} (ht : 0 < t) (t1 : t ≤ 1) (hy : 0 < y)
    (tiny : 2 * (Fintype.card I:ℝ) * L * t ≤ y^b)
    (vanish : ∑ i, (c i:ℝ)*y^(m i)*t^(r i) = 0) :
    1 ≤ 2 * (Fintype.card I:ℝ) * L * y := by
  classical
  obtain ⟨i,hi,smallest⟩ := leading c r m exists_ne unique
  have hn : 0 < (Fintype.card I:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hc : 1 ≤ |(c i:ℝ)| := by
    have hp : 1 ≤ |c i| := Int.add_one_le_iff.mpr (abs_pos.mpr hi)
    exact_mod_cast hp
  let n : ℝ := Fintype.card I
  let z := y^(m i)*t^(r i)
  let term (j : I) := (c j:ℝ)*y^(m j)*t^(r j)
  have hz : 0 < z := by unfold z; positivity
  have major : z ≤ |term i| := by
    unfold term z
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hy _),abs_of_pos (pow_pos ht _)]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc hz.le
  by_contra! lt
  have hL : 0 < L := by
    have := weight i
    have : 0 < |c i| := abs_pos.mpr hi
    omega
  have y1 : y ≤ 1 := by
    have hh : 1 ≤ 2 * (Fintype.card I:ℝ) * L := by
      have a : (0:ℕ) < Fintype.card I := by exact_mod_cast hn
      exact_mod_cast (show 1 ≤ 2 * Fintype.card I * L by
        have : 0 < 2 * Fintype.card I * L := by positivity
        omega)
    exact (le_mul_of_one_le_left hy.le hh).trans lt.le
  have minor (j : I) (ne : j ≠ i) : (2*n) * |term j| ≤ z := by
    by_cases hj : c j = 0
    · simpa [term,hj] using hz.le
    have hweight : |(c j:ℝ)| ≤ (L:ℝ) := by exact_mod_cast weight j
    unfold term z
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos hy _),abs_of_pos (pow_pos ht _)]
    rcases smallest j ne hj with smaller | ⟨same,smaller⟩
    · calc
        _ ≤ 2*n*((L:ℝ)*1*t^(r i+1)) := by
          have := pow_le_pow_of_le_one ht.le t1 smaller
          have : 0 ≤ n := hn.le
          gcongr
          exact pow_le_one₀ hy.le y1
        _ = (2*n*L*t)*t^(r i) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (tiny.trans (pow_le_pow_of_le_one hy.le y1 (deg i))) (by positivity)
    · calc
        _ ≤ 2*n*((L:ℝ)*y^(m i+1)*t^(r i)) := by
          rw [same]
          have : 0 ≤ n := hn.le
          have hm := pow_le_pow_of_le_one hy.le y1 smaller
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul hweight hm (by positivity) (by positivity)) (by positivity)) (by positivity)
        _ = (2*n*L*y)*(y^(m i)*t^(r i)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) lt.le
  let s := univ.erase i
  have zero : ∑ j, term j = 0 := vanish
  have sum : ∑ j ∈ s, term j = -term i := by
    rw [← add_sum_erase _ _ (mem_univ i)] at zero
    exact eq_neg_of_add_eq_zero_left (add_comm .. |>.trans zero)
  have small : (2*n) * |term i| ≤ n*z := by
    calc
      _ = (2*n) * |∑ j ∈ s, term j| := by rw [sum,abs_neg]
      _ ≤ (2*n) * ∑ j ∈ s, |term j| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by unfold n; positivity)
      _ ≤ ∑ _ ∈ s, z := by
        rw [mul_sum]
        exact sum_le_sum fun j hj => minor j (mem_erase.mp hj).1
      _ ≤ n*z := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast card_le_univ s) hz.le
  have := (mul_le_mul_of_nonneg_left major (show 0 ≤ 2*n by unfold n; positivity)).trans small
  have np : 0 < n := hn
  nlinarith

end WickedForests.Grid
