module
public import OrderlySplits.Probe
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {a b c d : α}

def ConstantPart (U S : Finset α) := ∀ x ∈ S, ∀ y ∈ S, x ∈ U ↔ y ∈ U

theorem isolate (p : partition4 A B C D) (i : a ∈ A) (j : b ∈ B) (k : c ∈ C) (l : d ∈ D)
    (m : U ∈ F) (g : ConstantPart U A) (h : ConstantPart U B)
    (r : ConstantPart U C) (t : ConstantPart U D) (n : ¬hasSide F A) :
    fork (cut U) a b d ≤ fork (cut U) c b d := by
  rw [fork_cut,fork_cut]
  split
  next f =>
    have v : ¬(c ∈ U ↔ b ∈ U) := by
      intro e
      apply n
      apply column_side m
      apply cut_eq_iff.mpr
      have q (x) : (x ∈ U ↔ a ∈ U) ↔ x ∈ A := by
        rcases parts p x with z|z|z|z
        · have := g x z.1 a i;tauto
        · have := h x z.2.1 b j;tauto
        · have := r x z.2.2.1 c k;tauto
        have := t x z.2.2.2 d l;tauto
      by_cases w : a ∈ U
      · left;ext x;simpa [w] using q x
      right;ext x;have := q x;rw [mem_compl];tauto
    rw [ite_eq_left ⟨f.1,v⟩]
  split <;> norm_num

theorem probe_constant (p : partition4 A B C D) {w : Finset α → ℝ}
    (e : delta (probe A B C D) = weighted F w) (n : ∀ U ∈ F, 0 ≤ w U)
    (m : U ∈ F) (t : 0 < w U) :
    ConstantPart U A ∧ ConstantPart U B ∧ ConstantPart U C ∧ ConstantPart U D := by
  have same {x y : α} (a : x ∈ A ↔ y ∈ A) (b : x ∈ B ↔ y ∈ B)
      (c : x ∈ C ↔ y ∈ C) (d : x ∈ D ↔ y ∈ D) : (x ∈ U ↔ y ∈ U) := by
    have z : delta (probe A B C D) x y = 0 := by
      apply sum_eq_zero
      intro u _
      apply sum_eq_zero
      intro v _
      apply cut_zero.mpr
      simp only [strictSide,mem_filter,mem_univ,probe,Pi.add_apply,cut,mem_union,a,b,c,d]
    rw [e,weighted] at z
    by_contra q
    have j : 0 < w U * cut U x y := by rw [cut_one.mpr q,mul_one];exact t
    exact (j.trans_le (single_le_sum (f := fun W => w W * cut W x y)
      (fun W l => mul_nonneg (n W l) (cut_nonneg W x y)) m)).ne z.symm
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro x v y z
    have := parts p x
    have := parts p y
    exact same (by tauto) (by tauto) (by tauto) (by tauto)

theorem force_corner (o : orderly F) (p : partition4 A B C D)
    (s : pairings F A B C) (r : hasSide F D) : hasSide F A := by
  obtain ⟨a,i⟩ := p.1
  obtain ⟨b,j⟩ := p.2.1
  obtain ⟨c,k⟩ := p.2.2.1
  obtain ⟨d,l⟩ := p.2.2.2.1
  obtain ⟨w,n,e⟩ := o _ (probe_in s r)
  have q := probe_forks p i j k l
  rw [e,fork_sum,fork_sum] at q
  by_contra f
  apply q.not_ge
  apply sum_le_sum
  intro U m
  rcases (n U m).eq_or_lt with g|g
  · simp [← g]
  obtain ⟨v,h,u,t⟩ := probe_constant p e n m g
  exact mul_le_mul_of_nonneg_left (isolate p i j k l m v h u t f) g.le

end OrderlySplits
