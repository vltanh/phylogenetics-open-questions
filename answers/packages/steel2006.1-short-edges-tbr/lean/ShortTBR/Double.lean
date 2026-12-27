module
public import ShortTBR.First
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def effective (y : ℝ) (a : Pt) := corr y*a.2/a.1

theorem cost_symm (h : ℝ) (a b : Pt) : cost h a b = cost h b a := by
  unfold cost
  ring

variable {y p : ℝ} {r s : Route}

theorem cost_bias (y : ℝ) (a b : Pt) (hb : 0 < b.1) :
    cost (corr y) a b = scalar a (effective y b)*b.1 := by
  unfold cost effective scalar
  field_simp

theorem old_limits (hy : 0 < y) (he : 1-2*p = corr y) (v : r.valid p p) :
    base y < (traceOf r).old.1 ∧ low y < effective y (traceOf r).old ∧
    effective y (traceOf r).old ≤ corr y := by
  have h := triangle hy he (original_valid v le_rfl le_rfl)
  have i : interior y (msg (r.original p)) := h
  rw [original_msg,he] at i
  obtain ⟨u,b,d⟩ := i
  simp only [send] at u b d
  have h' := (limits hy).1.trans u
  have g := mul_lt_mul_of_pos_right (slope_gt hy) (sub_pos.mpr u)
  unfold fixed at d
  unfold effective
  exact ⟨u,(lt_div_iff₀ h').mpr (by linarith),(div_le_iff₀ h').mpr b⟩

theorem pos_floor (hy : 0 < y) : 0 < floorJ y := by
  have h := (limits hy).1
  have k := (limits hy).2.2.2.2
  exact add_pos_of_pos_of_nonneg h (div_nonneg (mul_nonneg (sub_nonneg.mpr k.le)
    (sq_nonneg _)) (by norm_num))

theorem new_limits (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    (v : r.valid p p) (m : r.moved) :
    0 < (traceOf r).final.1 ∧ 0 ≤ effective y (traceOf r).final ∧
    effective y (traceOf r).final ≤ corr y := by
  obtain ⟨_,_,x,d,h⟩ := limits hy
  obtain ⟨i,j,_⟩ := moved_bounds hy he test v m
  have g := x.trans d
  have a := (pos_floor hy).trans_le i
  have b : p < 1/2 := by linarith
  have le : E (draw r false .both) (fun z => signOf z.2) ≤
      E (draw r false .both) (fun z => definite z.2) := by
    apply (pos_draw (by linarith) b.le v false .both).mono
    intro z
    cases z.2 <;> norm_num [definite,signOf]
  rw [(terminal_moments v b false).1,(terminal_moments v b false).2] at le
  simp [spin] at le
  exact ⟨a,div_nonneg (mul_nonneg g.le j) a.le,(div_le_iff₀ a).mpr
    (mul_le_mul_of_nonneg_left le g.le)⟩

theorem pair_bound (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    (v : r.valid p p) (w : s.valid p p) (m : r.moved) (n : s.moved)
    (a : effective y (traceOf r).final ≤ low y) (b : effective y (traceOf s).final ≤ low y) :
    cost (corr y) (traceOf r).old (traceOf s).old <
    cost (corr y) (traceOf r).final (traceOf s).final := by
  have i := old_covered hy he v (by cases r <;> simp_all [Route.moved,Route.branching])
  have j := old_covered hy he w (by cases s <;> simp_all [Route.moved,Route.branching])
  obtain ⟨u,hu,tu⟩ := i (fun u => -cost (corr y) u (traceOf s).old)
    (by intro t g k;simp [cost,mix,mixR];ring)
  obtain ⟨z,hz,tz⟩ := j (fun z => -cost (corr y) u z)
    (by intro t g k;simp [cost,mix,mixR];ring)
  apply lt_of_le_of_lt (neg_le_neg_iff.mp (tz.trans tu))
  apply lt_of_lt_of_le (test.pair u z hu hz)
  obtain ⟨_,_,x,d,h⟩ := limits hy
  have g := x.trans d
  obtain ⟨f,l,_⟩ := new_limits hy he test v m
  obtain ⟨e,k,_⟩ := new_limits hy he test w n
  have j₀ := pos_floor hy
  have z₀ : 0 ≤ 1-low y^2/corr y := by
    rw [sub_nonneg,div_le_iff₀ g];nlinarith
  have u₀ := mul_le_mul a b k x.le
  have o := mul_le_mul (moved_bounds hy he test v m).1 (moved_bounds hy he test w n).1 j₀.le f.le
  rw [sq]
  apply le_trans (mul_le_mul_of_nonneg_right o z₀)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (show effective y (traceOf r).final * effective y (traceOf s).final ≤ (low y)^2 by rw [sq];exact u₀) g.le) 1) (mul_nonneg f.le e.le))
  apply le_of_eq
  unfold cost effective
  field_simp

theorem fixed_end (r : Route) (h : ¬r.moved) : (traceOf r).final = (traceOf r).old := by
  cases r with
  | tip => rfl
  | step => exact False.elim (h trivial)
  | pair t u =>
    have z : attach (0,0) (msg t) = msg t := by simp [attach]
    have z' : tag (0,0) (msg t) = (msg t).swap := by simp [tag,Prod.swap]
    simp [traceOf,Trace.final,atEnd,z,z',tag_flip]

theorem improve (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y) (test : Tests y)
    (v : r.valid p p) (m : r.moved) (t : Pt)
    (f : 0 < t.1) (l : low y < effective y t) (u : effective y t ≤ corr y) :
    cost (corr y) (traceOf r).old t < cost (corr y) (traceOf r).final t := by
  rw [cost_bias _ _ _ f,cost_bias _ _ _ f]
  exact mul_lt_mul_of_pos_right (sub_pos.mp (single_move hy he ok test v m l u)) f

theorem prefer (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y) (test : Tests y)
    (v : r.valid p p) (w : s.valid p p) (m : r.moved) :
    cost (corr y) (traceOf r).old (traceOf s).old <
    cost (corr y) (traceOf r).final (traceOf s).final := by
  obtain ⟨f,l,u⟩ := old_limits hy he w
  have a := improve hy he ok test v m _ ((limits hy).1.trans f) l u
  by_cases n : s.moved
  · by_cases g : low y < effective y (traceOf r).final
    · obtain ⟨b,_,d⟩ := new_limits hy he test v m
      apply a.trans
      rw [cost_symm,cost_symm _ (traceOf r).final]
      exact improve hy he ok test w n _ b g d
    by_cases j : low y < effective y (traceOf s).final
    · obtain ⟨f',l',u'⟩ := old_limits hy he v
      obtain ⟨b,_,d⟩ := new_limits hy he test w n
      apply lt_trans _ (improve hy he ok test v m _ b j d)
      rw [cost_symm,cost_symm _ (traceOf r).old]
      exact improve hy he ok test w n _ ((limits hy).1.trans f') l' u'
    exact pair_bound hy he test v w m n (le_of_not_gt g) (le_of_not_gt j)
  rw [fixed_end s n]
  exact a

theorem strict_gap (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    (test : Tests y) (c : Cut) (v : c.valid p p) : 0 < E (scores c) id := by
  obtain ⟨_,_,x,d,_⟩ := limits hy
  have h := path_identity p (by linarith) c v
  rw [he] at h
  obtain ⟨_,_,l,r,m|n⟩ := v
  · linarith [prefer hy he ok test l r m]
  rw [cost_symm,cost_symm _ (traceOf c.left).old] at h
  linarith [prefer hy he ok test r l n]

theorem strict_graph (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (ok : Safe y)
    (test : Tests y) (n : ℕ) (g h : Edges) (k : TBR n g h)
    (v : Neighborhood (siteMass (n := n) p g) g p p) : 0 < meanGap n p g h := by
  obtain ⟨c,w,r⟩ := coverage v h k
  simpa only [← r id,id,meanGap] using strict_gap y p hy he ok test c w

end ShortTBR
