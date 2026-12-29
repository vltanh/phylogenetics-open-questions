module

public import SplitTest.Complete
public import SplitTest.LocalTable

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {n i j : ℕ} {q B : ℕ → ℕ → ℝ}

theorem diagram_value {S : Finset (ℕ × ℕ)} (q : ℕ → ℕ → ℝ)
    (h : IntervalTriangulation i j S) :
    ∃ T : Triangulation i j, T.product q = ∏ e ∈ S, q e.1 e.2 := by
  induction h with
  | side i => exact ⟨.edge _, by simp [Triangulation.product]⟩
  | split ik kj l r ih ir =>
    obtain ⟨L,vl⟩ := ih
    obtain ⟨R,vr⟩ := ir
    obtain ⟨abs,dis⟩ := decompose_triangle l r ik kj
    exact ⟨.join ik kj L R, by rw [Triangulation.product,vl,vr,prod_insert abs,prod_union dis]⟩

theorem value_diagram (q : ℕ → ℕ → ℝ) (T : Triangulation i j) :
    ∃ S, IntervalTriangulation i j S ∧ T.product q = ∏ e ∈ S, q e.1 e.2 := by
  induction T with
  | edge i => exact ⟨_,.side i,by simp [Triangulation.product]⟩
  | join ik kj _ _ ih ir =>
    obtain ⟨L,l,vl⟩ := ih
    obtain ⟨R,r,vr⟩ := ir
    obtain ⟨abs,dis⟩ := decompose_triangle l r ik kj
    exact ⟨_,.split ik kj l r, by rw [Triangulation.product,vl,vr,prod_insert abs,prod_union dis]⟩

variable {E : Type*} [Fintype E] [DecidableEq E] {D : E ↪ ℕ × ℕ}

omit [Fintype E] [DecidableEq E] in
theorem retained_prod (hd : labels n D) (outer : q 0 (n-1) = 1) (S : Finset E) :
    (∏ e ∈ insert (0,n-1) (S.map D), q e.1 e.2) = ∏ i ∈ S, factor D q i := by
  rw [prod_insert (outer_absent hd S),prod_map]
  simp [outer,factor]

theorem optimal_retained (hn : 4 ≤ n) (hd : labels n D)
    (h : Certificate n q B) (pq : ∀ i j, j < n → 0 ≤ q i j)
    (pB : ∀ i j, i < j → j < n → 0 ≤ B i j) (outer : q 0 (n-1) = 1) :
    IsGreatest {w : ℝ | ∃ S, MaxCompatible (crosses D) S ∧ (∏ i ∈ S, factor D q i) = w}
      (B 0 (n-1)) := by
  have opt := finite_table h pq pB (i:=0) (j:=n-1) (by omega) (by omega)
  constructor
  · obtain ⟨T,eq⟩ := opt.1
    obtain ⟨U,l,vl⟩ := value_diagram q T
    obtain ⟨S,c,rfl⟩ := lifted hn hd l
    rw [retained_prod hd outer] at vl
    exact ⟨_,(maximal_complete hn hd).mpr c,vl.symm.trans eq⟩
  rintro _ ⟨S,ms,rfl⟩
  obtain ⟨T,eq⟩ := diagram_value q ((maximal_complete hn hd).mp ms)
  rw [retained_prod hd outer] at eq
  exact opt.2 ⟨T,eq⟩

end SplitTest
