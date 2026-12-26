module
public import RankedDistance.Swap
public import RankedDistance.Gallery
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y Z : Chain n} {i j k l r : ℕ} {M N : Grid}

theorem flaws_congr (h : ∀ i < n, ∀ j < n, M i j = N i j) : flaws n M = flaws n N := by
  apply sum_congr rfl
  intro j u
  apply sum_congr rfl
  intro k v
  rw [mem_range] at u v
  have p : gap n M j k ↔ gap n N j k := by
    unfold gap rise
    refine exists_congr fun i => and_congr_right fun a => ?_
    rw [h _ a j (by omega),h _ a (j+1) (by omega),h _ a k (by omega),h _ a (k+1) (by omega)]
  simp only [p]

theorem stairs.one (s : stairs n M) (h : r+2 < n) :
    flaws n M ≤ flaws n (tighten M r) + 1 := by
  by_cases g : gap n M r (r+1)
  · exact (s.inversion_drop h g).le
  have z := flaws_congr (n := n) (M := tighten M r) (N := M)
    (fun _ t j _ => s.same h g t j)
  omega

theorem clean (h : ∀ i < n, ∀ j < n, M i j = max i j) : flaws n M = 0 := by
  apply sum_eq_zero
  intro j u
  apply sum_eq_zero
  intro k v
  rw [mem_range] at u v
  apply ite_eq_right
  rintro ⟨p,i,a,b,c⟩
  unfold rise at b c
  rw [h _ a j (by omega),h _ a (j+1) (by omega)] at b
  rw [h _ a k (by omega),h _ a (k+1) (by omega)] at c
  omega

def guards (X Z : Chain n) (M : Grid) :=
  ∀ i < n, ∀ j < n, ∀ k, cert (levelAt X i) (levelAt Z j) k → M i j ≤ k

theorem table_guards (v : tree X) (w : tree Y) : guards X Y (table X Y) := by
  intro i h j g k z
  obtain ⟨C,t⟩ := combine_exists (v.proper h) w g
  obtain ⟨D,d,m,f⟩ := z.witness (w.proper g).1.1
  have := d.small t.1 (fun U a => (t.2 U).mpr (f U a))
  rw [table,t.value]
  omega

theorem guards.step (z : guards X Y M) (v : valid Z) (h : r+2 < n)
    (e : ∀ j < n, j ≠ r+1 → levelAt Y j = levelAt Z j) :
    guards X Z (tighten M r) := by
  intro i g j l k t
  unfold tighten
  split
  next a =>
    subst j
    have lower := t.down (v.move l)
    have upper := t.up (v.info l).1 (v.move h)
    rw [← e r (by omega) (by omega)] at lower
    rw [← e (r+2) h (by omega)] at upper
    have := z i g r (by omega) k lower
    have := z i g (r+2) h (k+1) upper
    omega
  next a =>
    rw [← e j l a] at t
    exact z i g j l k t

theorem guarded_walk (v : tree X) (w : tree Y) (p : Walk valid Y k Z) :
    ∃ M, stairs n M ∧ guards X Z M ∧ flaws n (table X Y) ≤ flaws n M + k := by
  induction p with
  | nil _ => exact ⟨_,table_stairs v w,table_guards v w,le_rfl⟩
  | snoc q u d ih =>
    obtain ⟨M,s,t,b⟩ := ih
    obtain ⟨r,h,e⟩ := interior q.last u d
    exact ⟨_,s.reduce h,t.step u h e,by have := s.one h;omega⟩

theorem lower_bound (v : tree X) (w : tree Y) (p : Walk valid X k Y) :
    flaws n (table X Y) ≤ k := by
  obtain ⟨M,s,t,b⟩ := guarded_walk v w p.reverse
  have y : flaws n M = 0 := clean (fun i h j g =>
    le_antisymm (t i h j g _ (v.canonical h g)) (s.base i h j g))
  omega

end RankedDistance
