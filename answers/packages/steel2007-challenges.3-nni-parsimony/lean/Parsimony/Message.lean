module
public import Parsimony.Law
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

def amb (a w b v : ℝ) := (1-a-w)*v + w*(1-b-v) + a*b

def raw (a w b v : ℝ) := w*v + w*b + a*v

def err (p a w b v : ℝ) := p*(1-amb a w b v) + (1-2*p)*raw a w b v

def correct (t : Fringe) := present t - wrong t
def delta (t : Fringe) := present t - 2*wrong t

def Stats (t : Fringe) (a w : ℝ) : Prop :=
  ∀ (r : Bool) (f : Fitch → ℝ), E (outcome t r) f =
    (1-a-w)*f (single r) + w*f (single (!r)) + a*f .both

theorem read_stats {t : Fringe} {a w : ℝ} (h : Stats t a w) :
    ambiguous t = a ∧ wrong t = w := by
  constructor <;> simp [ambiguous, wrong, mass_eq, h false, single]

theorem tip_stats (p : ℝ) : Stats (.tip p) 0 p := by
  intro r f
  rw [outcome,E_map _ single,E_flip]
  ring

set_option maxHeartbeats 800000 in
theorem fork_stats {t u : Fringe} {a w b v : ℝ} (p : ℝ) (ht : Stats t a w)
    (hu : Stats u b v) : Stats (.fork p t u) (amb a w b v) (err p a w b v) := by
  intro r f
  have joint (z : Bool) :
      E (outcome t z) (fun x => E (outcome u z) (fun y => f (combine x y))) =
      (1-amb a w b v-raw a w b v)*f (single z) + raw a w b v*f (single (!z)) +
      amb a w b v*f .both := by
    rw [ht]
    simp only [hu z]
    cases z <;> simp [amb, raw, single, combine] <;> ring
  rw [outcome, E_bind, E_flip]
  simp only [E_bind,E_map _ (combine _), joint, Bool.not_not, err]
  ring

theorem stats (t : Fringe) : Stats t (ambiguous t) (wrong t) := by
  induction t with
  | tip p =>
    have h := tip_stats p
    rw [(read_stats h).1,(read_stats h).2]
    exact h
  | fork p t u ih jh =>
    have h := fork_stats p ih jh
    rw [(read_stats h).1,(read_stats h).2]
    exact h

theorem E_out (t : Fringe) (r : Bool) (f : Fitch → ℝ) :
    E (outcome t r) f = correct t*f (single r) + wrong t*f (single (!r)) +
      ambiguous t*f .both := stats t r f

@[simp] theorem tip_a (p : ℝ) : ambiguous (.tip p) = 0 := (read_stats (tip_stats p)).1
@[simp] theorem tip_w (p : ℝ) : wrong (.tip p) = p := (read_stats (tip_stats p)).2

theorem fork_a (p : ℝ) (t u : Fringe) : ambiguous (.fork p t u) =
    amb (ambiguous t) (wrong t) (ambiguous u) (wrong u) :=
  (read_stats (fork_stats p (stats t) (stats u))).1

theorem fork_w (p : ℝ) (t u : Fringe) : wrong (.fork p t u) =
    err p (ambiguous t) (wrong t) (ambiguous u) (wrong u) :=
  (read_stats (fork_stats p (stats t) (stats u))).2

theorem nonneg {t : Fringe} (ht : within 0 (1/2) t) :
    0 ≤ ambiguous t ∧ 0 ≤ wrong t ∧ 0 ≤ correct t := by
  have hh := pos_outcome ht false
  refine ⟨?_,?_,?_⟩
  · rw [ambiguous,mass_eq]
    exact hh _ fun x => by split <;> norm_num
  · rw [wrong,mass_eq]
    exact hh _ fun x => by split <;> norm_num
  · have h := hh (fun x => if x = .zero then 1 else 0) (by intro x; split <;> norm_num)
    simpa [E_out,single] using h

theorem ceiling {t : Fringe} {l P : ℝ} (ht : within l P t)
    (hl : 0 ≤ l) (hP : P ≤ 1/2) : l * present t ≤ wrong t := by
  have h := nonneg (weaken ht hl hP)
  have hs : 0 ≤ present t := by unfold correct at h; linarith
  cases t with
  | tip p => simpa [present] using ht.1
  | fork p t u =>
    obtain ⟨hp,hp',ht,hu⟩ := ht
    obtain ⟨ha,hw,_⟩ := nonneg (weaken ht hl hP)
    obtain ⟨hb,hv,_⟩ := nonneg (weaken hu hl hP)
    refine (mul_le_mul_of_nonneg_right hp hs).trans ?_
    rw [fork_w, present, fork_a, err]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by unfold raw; positivity))

end Parsimony
