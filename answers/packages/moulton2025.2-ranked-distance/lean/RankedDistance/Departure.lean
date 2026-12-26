module
public import RankedDistance.Saturation
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {Z : Chain n} {k r : ℕ}

theorem leave_tree (v : tree X) (w : tree Y) (u : valid Z) (a : ¬tree Z)
    (l : r+2 < n) (e : ∀ j < n, j ≠ r+1 → levelAt Y j = levelAt Z j) :
    guards X Z (table X Y) := by
  have h : r+1 < n := by omega
  have o : r < n := by omega
  have p : ¬partition (levelAt Z (r+1)) := by
    intro y
    apply a
    refine ⟨u,?_⟩
    intro i
    rw [← levelAt_fin Z i]
    by_cases b : i.val = r+1
    · rwa [b]
    rw [← e _ i.isLt b]
    exact (w.proper i.isLt).1.1
  intro i g j t k z
  by_cases b : j = r+1
  case neg =>
    rw [← e _ t b] at z
    exact table_guards v w i g j t k z
  subst j
  obtain ⟨E,f,q,d,y,m⟩ := z
  obtain ⟨D,dd,j,s⟩ := test_bound E q _ (start_proper n).1
  rw [start_card] at j
  have c (U) (b : U ∈ D) := m U (s U b).2
  by_cases cover : full D
  · obtain ⟨C,comb⟩ := combine_exists (v.proper g) w h
    have bound := dd.small comb.1 (by
      intro U b
      refine (comb.2 U).mpr ⟨(c U b).1,w.finer (Nat.le_succ _) l U ?_⟩
      have x := (w.proper l).1.1
      rw [e _ l (by omega)] at x ⊢
      exact uniform_upper (u.info h).1 p (u.move l) x
        (saturated ⟨dd,cover⟩ y (fun V a => (c V a).2) b))
    rw [table,comb.value]
    omega
  obtain ⟨C,comb⟩ := combine_exists (v.proper g) w o
  have bound := dd.strict_small cover comb.1 (by
    intro U b
    refine (comb.2 U).mpr ⟨(c U b).1,(c U b).2.lower ?_ (w.proper o).1.1⟩
    rw [e _ o (by omega)]
    exact u.move h)
  have maxCard := comb.1.1.le
  have smooth := ((table_stairs v w).smooth i g r h).2
  have val : table X Y i r = n - C.card := comb.value
  rw [val] at smooth
  omega

theorem guards.length (v : tree X) {M : Grid} (s : stairs n M)
    (z : guards X Z M) (q : Walk valid Z k X) : flaws n M ≤ k := by
  suffices ∀ {Y : Chain n} {m : ℕ}, Walk valid Z m Y →
      ∃ N, stairs n N ∧ guards X Y N ∧ flaws n M ≤ flaws n N + m by
    obtain ⟨N,t,b,c⟩ := this q
    have g : flaws n N = 0 := clean (fun i h j l =>
      le_antisymm (b i h j l _ (v.canonical h l)) (t.base i h j l))
    omega
  intro Y m w
  induction w with
  | nil _ => exact ⟨_,s,z,le_rfl⟩
  | snoc p u d ih =>
    obtain ⟨N,t,b,c⟩ := ih
    obtain ⟨r,h,e⟩ := interior p.last u d
    exact ⟨_,t.reduce h,b.step u h e,by have := t.one h;omega⟩

end RankedDistance
