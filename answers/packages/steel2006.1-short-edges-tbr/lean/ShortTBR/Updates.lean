module
public import ShortTBR.Moments
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def Blend (f : Pt → ℝ) := ∀ w a b, f (mix w a b) = mixR w (f a) (f b)

theorem blend_form {f : Pt → ℝ} (hf : Blend f) (a : Pt) :
    f a = f (0,0)+a.1*(f (1,0)-f (0,0))+a.2*(f (0,1)-f (0,0)) := by
  have h : mix (1/2) a (0,0) =
      mix (1/2) (mix a.1 (1,0) (0,0)) (mix a.2 (0,1) (0,0)) := by
    ext <;> simp only [mix,mixR] <;> ring
  have g := congrArg f h
  unfold Blend at hf
  simp only [hf,mixR] at g
  linarith

theorem combine_mean (t : Fringe) (b : Bool) (x : Fitch) :
    E (outcome t b) (fun y => (incoming b (combine x y)).1) =
      (attach (incoming b x) (msg t)).1 ∧
    E (outcome t b) (fun y => (incoming b (combine x y)).2) =
      (attach (incoming b x) (msg t)).2 := by
  rw [E_out,E_out]
  cases x <;> cases b <;>
    simp [single,combine,incoming,definite,spin,signOf,attach,msg,delta,present,correct] <;>
    (try constructor) <;> ring

theorem attach_avg {f : Pt → ℝ} (hf : Blend f) (t : Fringe) (b : Bool) (x : Fitch) :
    E (outcome t b) (fun y => f (incoming b (combine x y))) =
      f (attach (incoming b x) (msg t)) := by
  have unit (z : ℝ) : E (outcome t b) (fun _ => z) = z := by
    rw [E_out];unfold correct present;ring
  simp_rw [fun y => blend_form hf (incoming b (combine x y)),E_add,E_scale,
    unit,(combine_mean t b x).1,(combine_mean t b x).2]
  exact (blend_form hf _).symm

theorem tag_flip (a b : Pt) : tag a.swap b = (attach a b).swap := by
  ext <;> simp [tag,attach] <;> ring

theorem mass_flip {f : Pt → ℝ} (hf : Blend f) (q : ℝ) (b : Bool) (x : Fitch) :
    E (flip q b) (fun z => f (incoming z x)) = f (send (1-2*q) (incoming b x)) := by
  have e : send (1-2*q) (incoming b x) = mix (1-q) (incoming b x) (incoming (!b) x) := by
    cases b <;> ext <;> simp [send,incoming,mix,mixR,spin] <;> ring
  rw [E_flip,e,hf,mixR];ring

theorem sign_flip {f : Pt → ℝ} (hf : Blend f) (q : ℝ) (hq : 0 < 1-2*q)
    (b : Bool) (x : Fitch) :
    E (flip q b) (fun z => spin z*f (incoming z x).swap) =
    spin b*((1-2*q)*f (crossTag (1-2*q) (incoming b x).swap)) := by
  have h := hq.ne'
  have e : crossTag (1-2*q) (incoming b x).swap =
      mix ((1-q)/(1-2*q)) (incoming b x).swap (incoming (!b) x).swap := by
    cases b <;> ext <;> simp [crossTag,incoming,mix,mixR,spin] <;> field_simp <;> ring
  have a : spin (!b) = -spin b := by cases b <;> simp [spin]
  rw [E_flip,e,hf,mixR,a]
  have r := mul_div_cancel₀ (1-q) h
  linear_combination (spin b*(f (incoming (!b) x).swap - f (incoming b x).swap)) * r

theorem terminal_avg (t : Fringe) (b : Bool) (x : Fitch) :
    E (outcome t b) (fun y => definite (combine x y)) =
      (attach (incoming b x) (msg t)).1 ∧
    E (outcome t b) (fun y => signOf (combine x y)) =
      spin b*(attach (incoming b x) (msg t)).2 := by
  obtain ⟨u,v⟩ := combine_mean t b x
  refine ⟨u,?_⟩
  simp only [incoming,E_mul] at v ⊢
  cases b <;> simp only [spin,Bool.false_eq_true,↓reduceIte] at * <;> linarith

theorem avg_next (t : Fringe) (b : Bool) (x : Fitch) (f : Pt → ℝ) (hf : Blend f) :
    E (outcome t b) (fun y => spin b*f (incoming b (combine x y)).swap) =
      spin b*f (tag (incoming b x).swap (msg t)) := by
  have l : Blend (fun a => f a.swap) := fun w a c => hf w a.swap c.swap
  rw [E_mul,tag_flip]
  exact congrArg (spin b * ·) (attach_avg l _ _ _)

end ShortTBR
