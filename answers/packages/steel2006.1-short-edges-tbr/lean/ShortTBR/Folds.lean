module
public import ShortTBR.Updates
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

theorem new_moments {v : Route} {p : ℝ} (val : v.valid p p)
    (hp : p < 1/2) (b : Bool) (x : Fitch) :
    E (draw v b x) (fun z => definite z.2) = (traceOf v).massAt (incoming b x) ∧
    E (draw v b x) (fun z => signOf z.2) = spin b*(traceOf v).signedAt (incoming b x).swap := by
  induction v generalizing b x with
  | tip =>
    cases b <;> simp [draw,E,single,spin,signOf,definite,traceOf,leafTrace]
  | pair t u =>
    have g : Blend (fun a => (attach a (msg u)).1) := by
      intro w a c
      dsimp only
      rw [attach_mix]
      rfl
    have d : Blend (fun a => (tag a (msg u)).1) := by
      intro w a c
      dsimp only
      rw [tag_mix]
      rfl
    have sd := avg_next t b x _ d
    simp only [tag_flip] at sd
    have mp (y : Fitch) := E_map (outcome u b) (fun z => (combine y z,combine (combine x y) z))
    simp only [draw,E_bind,mp,
      (terminal_avg u b _).1,(terminal_avg u b _).2,traceOf,atEnd,tag_flip]
    exact ⟨attach_avg g t b x,sd⟩
  | step t q v ih =>
    have h : 0 < 1-2*q := by linarith [val.2.2.1]
    have m : Blend (traceOf v).massAt := fun w a c => (trace_flat v w a c).1
    have s : Blend (traceOf v).signedAt := fun w a c => (trace_flat v w a c).2
    have g : Blend (fun a => (traceOf v).massAt (send (1-2*q) a)) := by
      intro w a c
      dsimp only
      rw [send_mix,m]
    have d : Blend (fun a => (1-2*q)*(traceOf v).signedAt (crossTag (1-2*q) a)) := by
      intro w a c
      dsimp only
      rw [cross_mix,s,mixR,mixR]
      ring
    specialize ih val.2.2.2.2
    have mp (y : Fitch) (i : Bool) := E_map (draw v i (combine x y)) (fun z => (combine y z.1,z.2))
    simp only [draw,E_bind,mp,(ih _ _).1,
      (ih _ _).2,mass_flip m,sign_flip s q h,traceOf,advance]
    exact ⟨attach_avg g t b x,avg_next t b x _ d⟩

theorem terminal_moments {v : Route} {p : ℝ} (val : v.valid p p)
    (hp : p < 1/2) (b : Bool) :
    E (draw v b .both) (fun z => definite z.2) = (traceOf v).final.1 ∧
    E (draw v b .both) (fun z => signOf z.2) = spin b*(traceOf v).final.2 := by
  simpa [incoming,definite,signOf,Trace.final] using new_moments val hp b .both

theorem conflict_eq (a b : Fitch) :
    2*conflict a b = definite a*definite b-signOf a*signOf b := by
  cases a <;> cases b <;> norm_num [definite,signOf,conflict]

theorem conflict_mean (c : Cut) (b : Bool) (f : Both → Fitch) :
    2*E (joint c b) (fun z => conflict (f z.1) (f z.2)) =
    E (draw c.left false .both) (fun z => definite (f z)) *
    E (draw c.right b .both) (fun z => definite (f z)) -
    E (draw c.left false .both) (fun z => signOf (f z)) *
    E (draw c.right b .both) (fun z => signOf (f z)) := by
  rw [← E_mul]
  simp only [conflict_eq,E_sub]
  rw [joint_prod _ _ (fun z => definite (f z)) (fun z => definite (f z)),
    joint_prod _ _ (fun z => signOf (f z)) (fun z => signOf (f z))]

theorem path_identity (p : ℝ) (hp : p < 1/2) (c : Cut) (v : c.valid p p) :
    2*E (scores c) id =
    cost (1-2*p) (traceOf c.left).final (traceOf c.right).final -
    cost (1-2*p) (traceOf c.left).old (traceOf c.right).old := by
  have l := terminal_moments v.2.2.1 hp false
  have r := terminal_moments v.2.2.2.1 hp
  have u (b : Bool) := conflict_mean c b Prod.fst
  have z (b : Bool) := conflict_mean c b Prod.snd
  simp only [(old_moments _ _).1,(old_moments _ _).2] at u
  simp only [l.1,l.2,(r _).1,(r _).2] at z
  rw [mean_site,le_antisymm v.2.1 v.1]
  unfold before after cost
  have a := u false
  have d := u true
  have e := z false
  have f := z true
  simp only [spin, Bool.false_eq_true,↓reduceIte] at a d e f
  linear_combination (1-p)*(e-a)+p*(f-d)

end ShortTBR
