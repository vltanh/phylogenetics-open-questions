module
public import ShortTBR.Envelope
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

theorem extend_left (h : ℝ) (t : Trace) (ht : Flat t) (a b : Pt) (w : ℝ) :
    advance h (mix w a b) t = mixTrace w (advance h a t) (advance h b t) := by
  unfold advance mixTrace
  simp only [attach_mix,attach_mix',send_mix,tag_mix',cross_mix,(ht w _ _).1,(ht w _ _).2]
  congr 1
  funext
  unfold mixR
  ring

theorem extend_right (h : ℝ) (a : Pt) (t u : Trace) (w : ℝ) :
    advance h a (mixTrace w t u) = mixTrace w (advance h a t) (advance h a u) := by
  simp only [advance,mixTrace,send_mix,attach_mix']
  congr 1
  funext
  unfold mixR
  ring

theorem end_left (a b c : Pt) (w : ℝ) :
    atEnd (mix w a b) c = mixTrace w (atEnd a c) (atEnd b c) := by
  simp only [atEnd,mixTrace,attach_mix',attach_mix,tag_mix',tag_mix]
  rfl

theorem end_right (a b c : Pt) (w : ℝ) :
    atEnd c (mix w a b) = mixTrace w (atEnd c a) (atEnd c b) := by
  simp only [atEnd,mixTrace,attach_mix',tag_mix']
  rfl

theorem word_min (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (r : Route)
    (v : r.valid p p) (m : r.branching) (f : Trace → ℝ) (hf : BlendTrace f) :
    ∃ t, Word y r.dist t ∧ f t ≤ f (traceOf r) := by
  induction r generalizing f with
  | tip => exact False.elim m
  | pair a b =>
    obtain ⟨u,hu,i⟩ := fringe_covered hy he v.1 (fun u => f (atEnd u (msg b)))
      (by intro w g j; dsimp only;rw [end_left,hf])
    obtain ⟨z,hz,j⟩ := fringe_covered hy he v.2 (fun z => f (atEnd u z))
      (by intro w g j; dsimp only;rw [end_right,hf])
    exact ⟨_,.last hu hz,j.trans i⟩
  | step a q s ih =>
    obtain ⟨a',l,u,m',v'⟩ := v
    have eq := le_antisymm u l
    obtain ⟨z,hz,i⟩ := fringe_covered hy he a' (fun z => f (advance (corr y) z (traceOf s)))
      (by intro w g j;dsimp only;rw [extend_left _ _ (trace_flat s),hf])
    obtain ⟨t,ht,j⟩ := ih v' m' (fun t => f (advance (corr y) z t))
      (by intro w g j;dsimp only;rw [extend_right,hf])
    rw [traceOf,eq,he,Route.dist]
    exact ⟨_,.cons hz ht,j.trans i⟩

theorem short_word (y p : ℝ) (hy : 0 < y) (he : 1-2*p = corr y) (test : ShortTests y)
    (r : Route) (v : r.valid p p) (m : r.branching) (l : 2 ≤ r.dist) (u : r.dist ≤ 5)
    (b : ℝ) (lb : low y ≤ b) (ub : b ≤ corr y) : 0 < premium (traceOf r) b := by
  obtain ⟨e,h,g⟩ := endpoint (premium (traceOf r)) lb ub (by unfold premium scalar; ring)
  obtain ⟨t,ht,le⟩ := word_min y p hy he r v m (fun t => premium t e) (by
    intro w a c
    simp [mixTrace,Trace.final,premium,scalar,mix,mixR]
    ring)
  exact (test _ t l u ht e h).trans_le (le.trans g)

end ShortTBR
