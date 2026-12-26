module
public import ShortTBR.Graph
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def Flat (t : Trace) := ∀ (w : ℝ) (a b : Pt),
  t.massAt (mix w a b) = mixR w (t.massAt a) (t.massAt b) ∧
  t.signedAt (mix w a b) = mixR w (t.signedAt a) (t.signedAt b)

theorem attach_mix (a b c : Pt) (w : ℝ) :
    attach (mix w a b) c = mix w (attach a c) (attach b c) := by
  ext <;> simp [attach,mix,mixR] <;> ring

theorem tag_mix (a b c : Pt) (w : ℝ) :
    tag (mix w a b) c = mix w (tag a c) (tag b c) := by
  ext <;> simp [tag,mix,mixR] <;> ring

theorem send_mix (h : ℝ) (a b : Pt) (w : ℝ) :
    send h (mix w a b) = mix w (send h a) (send h b) := by
  ext <;> simp [send,mix,mixR]; ring

theorem cross_mix (h : ℝ) (a b : Pt) (w : ℝ) :
    crossTag h (mix w a b) = mix w (crossTag h a) (crossTag h b) := by
  ext <;> simp [crossTag,mix,mixR]; ring

theorem trace_flat (r : Route) : Flat (traceOf r) := by
  induction r with
  | tip => intro w a b; simp [traceOf,leafTrace,mixR]
  | pair t u =>
    intro w a b
    simp only [traceOf,atEnd,attach_mix,tag_mix]
    exact ⟨rfl,rfl⟩
  | step t q v ih =>
    intro w a b
    simp only [traceOf,advance,attach_mix,tag_mix,send_mix,cross_mix,(ih w _ _).1,(ih w _ _).2]
    unfold mixR
    exact ⟨trivial, by ring⟩

theorem msg_fork (q : ℝ) (t u : Fringe) :
    msg (.fork q t u) = send (1-2*q) (attach (msg t) (msg u)) := by
  ext <;> simp [msg,delta,present,fork_a,fork_w,amb,err,raw,send,attach] <;> ring

theorem original_msg (q : ℝ) (v : Route) :
    msg (v.original q) = send (1-2*q) (traceOf v).old := by
  induction v generalizing q with
  | tip => simp [msg,Route.original,traceOf,leafTrace,present,delta,send]
  | pair => rw [Route.original,msg_fork]; rfl
  | step a p v ih => rw [Route.original,msg_fork,ih];rfl

def spin (b : Bool) : ℝ := if b then -1 else 1
def signOf : Fitch → ℝ
  | .zero => 1
  | .one => -1
  | .both => 0

def definite : Fitch → ℝ
  | .both => 0
  | _ => 1

def incoming (b : Bool) (x : Fitch) : Pt := (definite x, spin b*signOf x)

theorem old_moments (v : Route) (b : Bool) :
    E (draw v b .both) (fun z => definite z.1) = (traceOf v).old.1 ∧
    E (draw v b .both) (fun z => signOf z.1) = spin b*(traceOf v).old.2 := by
  have h := original_msg 0 v
  simp [msg,send] at h
  rw [original_law _ _ _ definite,original_law _ _ _ signOf,E_out,E_out,← h]
  cases b <;> simp [correct,delta,single,definite,signOf,spin] <;> ring

end ShortTBR
