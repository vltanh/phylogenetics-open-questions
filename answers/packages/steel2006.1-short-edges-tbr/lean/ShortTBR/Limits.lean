module
public import ShortTBR.Bands
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

variable {y p : ℝ} {a b c : Pt}

theorem mass_finish (test : Tests y) (ca : Covered (localV y) a)
    (cb : Covered (vertex y) b) (cc : Covered (vertex y) c) :
    floorJ y ≤ (attach (attach a b) c).1 := by
  obtain ⟨i,hi,u⟩ := ca (fun i => (attach (attach i b) c).1) (by
    intro w g j;dsimp only;rw [attach_mix,attach_mix];rfl)
  obtain ⟨j,hj,v⟩ := cb (fun j => (attach (attach i j) c).1) (by
    intro w g j;dsimp only;rw [attach_mix',attach_mix];rfl)
  obtain ⟨k,hk,t⟩ := cc (fun k => (attach (attach i j) k).1) (by
    intro w g j;dsimp only;rw [attach_mix'];rfl)
  exact (test.finish _ _ _ hi hj hk).trans (t.trans (v.trans u))

theorem sign_finish (test : Tests y) (ca : Covered (signedV y) a)
    (cb : Covered (vertex y) b) :
    0 ≤ (tag a b).1 ∧ (tag a b).1 ≤ 3-2*corr y := by
  obtain ⟨i,hi,u⟩ := ca (fun i => (tag i b).1) (by
    intro w g j;dsimp only;rw [tag_mix];rfl)
  obtain ⟨j,hj,v⟩ := cb (fun j => (tag i j).1) (by
    intro w g j;dsimp only;rw [tag_mix'];rfl)
  obtain ⟨k,hk,t⟩ := ca (fun k => -(tag k b).1) (by
    intro w g j;dsimp only;rw [tag_mix];simp [mix,mixR];ring)
  obtain ⟨r,hr,z⟩ := cb (fun r => -(tag k r).1) (by
    intro w g j;dsimp only;rw [tag_mix'];simp [mix,mixR];ring)
  exact ⟨(test.last _ _ hi hj).1.trans (v.trans u),
    (neg_le_neg_iff.mp (z.trans t)).trans (test.last _ _ hk hr).2⟩

theorem pass_local (hy : 0 < y) (test : Tests y) (ca : Covered (localV y) a)
    (cb : Covered (vertex y) b) : Covered (localV y) (send (corr y) (attach a b)) := by
  apply ca.apply₂ cb (fun i j => send (corr y) (attach i j))
  · intros;rw [attach_mix,send_mix]
  · intros;rw [attach_mix',send_mix]
  exact fun _ _ u v => local_cover hy (test.step _ _ u v)

theorem pass_signed (test : Tests y) (ca : Covered (signedV y) a)
    (cb : Covered (vertex y) b) : Covered (signedV y) (tag (crossTag (corr y) a) b) := by
  apply ca.apply₂ cb (fun i j => tag (crossTag (corr y) i) j)
  · intros;rw [cross_mix,tag_mix]
  · exact fun u v c w => tag_mix' u v _ w
  exact fun _ _ u v => signed_cover test.width.1 test.width.2 (test.track _ _ u v)

theorem pass_bounds (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    {r : Route} (v : r.valid p p) (r' : r.branching)
    (ca : Covered (localV y) a) (cb : Covered (signedV y) b) :
    floorJ y ≤ (traceOf r).massAt a ∧
    0 ≤ (traceOf r).signedAt (crossTag (corr y) b) ∧
    (traceOf r).signedAt (crossTag (corr y) b) ≤ (3-2*corr y)*(corr y)^r.dist := by
  induction r generalizing a b with
  | tip => exact False.elim r'
  | pair t u =>
    have h := fringe_covered hy he v.1
    have k := fringe_covered hy he v.2
    simp only [traceOf,atEnd,Route.dist,pow_zero,mul_one]
    exact ⟨mass_finish test ca h k,sign_finish test (pass_signed test cb h) k⟩
  | step t q r ih =>
    obtain ⟨a',l,u,m',v'⟩ := v
    have g := fringe_covered hy he a'
    obtain ⟨j,d,s⟩ := ih v' m' (pass_local hy test ca g) (pass_signed test cb g)
    have ch := (limits hy).2.2.1.trans (limits hy).2.2.2.1
    simp only [traceOf,advance,le_antisymm u l,he,Route.dist,pow_succ]
    exact ⟨j,mul_nonneg ch.le d,by linarith [mul_le_mul_of_nonneg_left s ch.le]⟩

theorem moved_bounds (hy : 0 < y) (he : 1-2*p = corr y) (test : Tests y)
    {r : Route} (v : r.valid p p) (m : r.moved) :
    floorJ y ≤ (traceOf r).final.1 ∧ 0 ≤ (traceOf r).final.2 ∧
    (traceOf r).final.2 ≤ (3-2*corr y)*(corr y)^r.dist := by
  cases r with
  | tip | pair => exact False.elim m
  | step a q r =>
    obtain ⟨a',l,u,m',v'⟩ := v
    have g := fringe_covered hy he a'
    have j := g.map (send (corr y)) (send_mix _)
      (fun _ h => local_cover hy (test.initial _ h).1)
    have k := g.map Prod.swap (fun _ _ _ => rfl)
      (fun _ h => signed_cover test.width.1 test.width.2 (test.initial _ h).2)
    obtain ⟨f,d,s⟩ := pass_bounds hy he test v' m' j k
    have ch := (limits hy).2.2.1.trans (limits hy).2.2.2.1
    have z : attach (0,0) (msg a) = msg a := by simp [attach]
    have z' : tag (0,0) (msg a) = (msg a).swap := by simp [tag,Prod.swap]
    simp only [Trace.final,traceOf,advance,le_antisymm u l,he,Route.dist,pow_succ,z,z']
    exact ⟨f,mul_nonneg ch.le d,by linarith [mul_le_mul_of_nonneg_left s ch.le]⟩

end ShortTBR
