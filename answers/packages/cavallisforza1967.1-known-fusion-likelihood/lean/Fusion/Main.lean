module
public import Fusion.Defs
import Mathlib.Tactic

public noncomputable section
namespace Fusion
open scoped BigOperators

/-- A donor can be selected on each pulse precisely when the chosen nodes cover
all unordered pairs of parents. This also works for repeated pairs. -/
theorem donor_cover {V H : Type*} (parents : H → V × V) (s : Set V) :
    covers parents s ↔ ∃ donor : H → V, (∀ h, donor h ∈ s) ∧
      ∀ h, donor h = (parents h).1 ∨ donor h = (parents h).2 := by
  classical
  constructor
  · intro h
    let choose (i : H) := if (parents i).1 ∈ s then (parents i).1 else (parents i).2
    refine ⟨choose, ?_, ?_⟩
    · intro i
      by_cases hi : (parents i).1 ∈ s
      · simp [choose,hi]
      · simpa [choose,hi] using (h i).resolve_left hi
    · intro i
      by_cases hi : (parents i).1 ∈ s <;> simp [choose,hi]
  · rintro ⟨donor,hs,hw⟩ i
    rcases hw i with h | h
    · exact Or.inl (h ▸ hs i)
    · exact Or.inr (h ▸ hs i)

theorem two_shared {V : Type*} [DecidableEq V] (a b c d : V) :
    (∃ s : Finset V, s.card ≤ 1 ∧ (a ∈ s ∨ b ∈ s) ∧ (c ∈ s ∨ d ∈ s)) ↔
      (a = c ∨ a = d ∨ b = c ∨ b = d) := by
  constructor
  · rintro ⟨s,hs,h₁,h₂⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (Finset.card_le_one.mp hs _ h₁ _ h₂)
    · exact Or.inr (Or.inl (Finset.card_le_one.mp hs _ h₁ _ h₂))
    · exact Or.inr (Or.inr (Or.inl (Finset.card_le_one.mp hs _ h₁ _ h₂)))
    · exact Or.inr (Or.inr (Or.inr (Finset.card_le_one.mp hs _ h₁ _ h₂)))
  · rintro (h | h | h | h)
    · exact ⟨{a}, by simp, Or.inl (by simp), Or.inl (by simp [h])⟩
    · exact ⟨{a}, by simp, Or.inl (by simp), Or.inr (by simp [h])⟩
    · exact ⟨{b}, by simp, Or.inr (by simp), Or.inl (by simp [h])⟩
    · exact ⟨{b}, by simp, Or.inr (by simp), Or.inr (by simp [h])⟩

/-- Independent, exhaustive enumeration equals the ordinary tree messages. -/
theorem prune_eq {K : Type} [Fintype K] (t : Forest) (f : Kernel t K) (p : K) :
    prune t f p = ∑ x : Config K t, weight t f p x := by
  classical
  induction t generalizing p with
  | empty =>
    let : Unique (Config K .empty) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
    rfl
  | branch a b ia ib =>
    change (∑ x, f (.inl ()) p x * prune a _ x) * prune b _ p =
      ∑ x : K × Config K a × Config K b,
        f (.inl ()) p x.1 * weight a _ x.1 x.2.1 * weight b _ p x.2.2
    simp_rw [ia, ib, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]

private theorem unanimous {A B : Type} (P : Unit ⊕ (A ⊕ B) → Prop) :
    (∀ i, P i) ↔ P (.inl ()) ∧ (∀ i, P (child i)) ∧ (∀ i, P (sibling i)) := by
  constructor
  · exact fun h => ⟨h _,fun _ => h _,fun _ => h _⟩
  · rintro ⟨h₀,h₁,h₂⟩ (⟨⟩ | (i|j))
    · exact h₀
    · exact h₁ i
    · exact h₂ j

theorem mask_weight {K : Type} (t : Forest) (f : Kernel t K) (p : K) (x : Config K t)
    (ok : Address t → K → Prop) :
    letI := Classical.propDecidable
    weight t (masked f ok) p x =
      if ∀ i, ok i (read t x i) then weight t f p x else 0 := by
  classical
  induction t generalizing p with
  | empty => simp [weight,Address,read]
  | branch a b ia ib =>
    obtain ⟨v,vc,vs⟩ := x
    let okc (i : Address a) := ok (child i)
    let oks (i : Address b) := ok (sibling i)
    change (if ok (.inl ()) v then f (.inl ()) p v else 0) *
      weight a (masked (fun i => f (child i)) okc) v vc *
      weight b (masked (fun i => f (sibling i)) oks) p vs = _
    rw [ia,ib]
    have hall : (∀ i, ok i (read (.branch a b) (v,vc,vs) i)) ↔
        ok (.inl ()) v ∧ (∀ i, okc i (read a vc i)) ∧ (∀ j, oks j (read b vs j)) :=
      unanimous _
    by_cases h0 : ok (.inl ()) v <;> by_cases hc : ∀ i, okc i (read a vc i)
      <;> by_cases hs : ∀ j, oks j (read b vs j)
      <;> simp [hall,h0,hc,hs,weight]

/-- On the left the donor values come from the same joint assignment as the
primary parent and its child. On the right they are fixed, reducing each
likelihood to a tree kernel with local agreement indicators. -/
theorem fusion_likelihood {D K : Type} [Fintype D] [Fintype K] (t : Forest)
    (donor : D → Address t) (f : (D → K) → Kernel t K) (rootParent : K) :
    letI := Classical.propDecidable
    (∑ x : Config K t, weight t (f (fun d => read t x (donor d))) rootParent x) =
      ∑ env : D → K, prune t
        (masked (f env) (fun i s => ∀ d, donor d = i → env d = s)) rootParent := by
  classical
  simp_rw [prune_eq,mask_weight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he (env : D → K) :
      (∀ i d, donor d = i → env d = read t x i) ↔ env = fun d => read t x (donor d) := by
    constructor
    · intro h
      exact funext fun d => h _ d rfl
    · rintro rfl i d rfl
      rfl
  simp_rw [he]
  simp

theorem pulse_squared (w a b : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    squareRootPulse w a b ^ 2 = w*a^2 + (1-w)*b^2 := by
  apply Real.sq_sqrt
  exact add_nonneg (mul_nonneg hw (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hw') (sq_nonneg _))

theorem pulse_unit {I : Type*} [Fintype I] (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (a b : I → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) :
    ∑ i, squareRootPulse w (a i) (b i) ^ 2 = 1 := by
  simp_rw [pulse_squared _ _ _ hw hw']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]
  ring

theorem pulse_eq_chord (w a b : ℝ) (hw : 0 < w) (hw' : w < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squareRootPulse w a b = w*a + (1-w)*b ↔ a = b := by
  have hr := pulse_squared w a b hw.le hw'.le
  constructor
  · intro he
    rw [he] at hr
    have hz : w*(1-w)*(a-b)^2 = 0 := by nlinarith [hr]
    have hsq := (mul_eq_zero.mp hz).resolve_left (mul_pos hw (sub_pos.mpr hw')).ne'
    nlinarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    unfold squareRootPulse
    rw [show w*a^2+(1-w)*a^2 = a^2 by ring, Real.sqrt_sq ha]
    ring

theorem two_copy_example :
    let heterozygous := fun p : ℝ => 2*p*(1-p)
    heterozygous ((0+1)/2) = 1/2 ∧ (heterozygous 0 + heterozygous 1)/2 = 0 := by
  norm_num

end Fusion
