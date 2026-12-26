module
public import ShortTBR.Draw
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

def mark (b : Bool) (x : Fitch) : ℝ := if x = single b then 1 else 0
def matchProb (p : ℝ) (b z : Bool) := if b = z then 1-p else p

variable {u P : ℝ} {r : Route} {c : Cut}

theorem mark_nonneg (b : Bool) (x : Fitch) : 0 ≤ mark b x := by
  unfold mark; split <;> norm_num

theorem mark_mass (t : Fringe) (b : Bool) :
    E (outcome t b) (mark b) = correct t := by
  cases b <;> simp [E_out,mark,single]

theorem mark_wrong (t : Fringe) (b : Bool) :
    E (outcome t b) (mark (!b)) = wrong t := by
  cases b <;> simp [E_out,mark,single]

theorem root_error (hu : 0 < u) (hp : P ≤ 1/96) (v : r.valid u P) (b : Bool) (a : Fitch) :
    E (draw r b a) (fun k => mark (!b) k.1) ≤ 441*P^2/64 := by
  rw [original_law _ _ _ (mark (!b)),mark_wrong]
  have est (s t : Fringe) (h : within u P s) (g : within u P t) :
      wrong (.fork 0 s t) ≤ 441*P^2/64 := by
    obtain ⟨a₁,w₁⟩ := small_box hu hp h
    obtain ⟨a₂,w₂⟩ := small_box hu hp g
    obtain ⟨b₁,v₁,_⟩ := nonneg (weaken h hu.le (by linarith))
    obtain ⟨b₂,v₂,_⟩ := nonneg (weaken g hu.le (by linarith))
    have p : 0 ≤ P := by linarith
    rw [fork_w,err]
    simp only [mul_zero,zero_mul,sub_zero,one_mul,zero_add]
    unfold raw
    calc
      _ ≤ 9*P/8*(9*P/8)+9*P/8*(5*P/2)+5*P/2*(9*P/8) := by gcongr
      _ = _ := by ring
  cases r with
  | tip => rw [Route.original,tip_w]; positivity
  | pair => exact est _ _ v.1 v.2
  | step t q s =>
    obtain ⟨h,l,g,_,k⟩ := v
    exact est _ _ h (original_valid k l g)

theorem pair_lower (hu : 0 < u) (hp : P ≤ 1/96) {t s : Fringe}
    (h : within u P t) (g : within u P s) (b : Bool) (a : Fitch) :
    1-29*P/4 ≤ E (draw (.pair t s) b a) (fun k => mark b k.2) := by
  obtain ⟨_,_,c,_,l⟩ := small_bounds hu hp h
  obtain ⟨_,_,d,_,k⟩ := small_bounds hu hp g
  have p : P ≤ 1/2 := by linarith
  calc
    _ ≤ (1-29*P/8)*(1-29*P/8) := by nlinarith [sq_nonneg P]
    _ ≤ correct t * correct s := mul_le_mul l k (by linarith) c
    _ ≤ _ := by
      rw [← mark_mass t b,← mark_mass s b,← E_scale,draw,E_bind]
      apply (pos_outcome (weaken h hu.le p) b).mono
      intro y
      rw [E_map _ (fun w => (combine y w,combine (combine a y) w)), ← E_mul]
      apply (pos_outcome (weaken g hu.le p) b).mono
      intro x
      cases b <;> cases a <;> cases y <;> cases x <;> norm_num [mark,single,combine]

theorem step_E (t : Fringe) (q : ℝ) (s : Route) (b : Bool) (a : Fitch) (f : Fitch → ℝ) :
    E (draw (.step t q s) b a) (fun k => f k.2) =
    E (outcome t b) fun y => E (flip q b) fun z => E (draw s z (combine a y)) fun k => f k.2 := by
  rw [draw,E_bind]
  congr 1
  funext y
  rw [E_bind]
  congr 1
  funext r
  exact E_map _ (fun w : Both => (combine y w.1,w.2)) _

theorem front_lower (hu : 0 < u) (hp : P ≤ 1/96) (pp : u ≤ P)
    (v : r.valid u P) (b z : Bool) (a : Fitch) :
    (1-29*P/4)*matchProb r.parity b z ≤ E (draw r b a) (fun k => mark z k.2) := by
  have half : P ≤ 1/2 := by linarith
  induction r generalizing b a with
  | tip =>
    cases b <;> cases z <;> simp [draw,E,mark,single,Route.parity,matchProb] <;> linarith
  | pair t s =>
    by_cases e : b = z
    · subst z
      simpa [Route.parity,matchProb] using pair_lower hu hp v.1 v.2 b a
    simp only [Route.parity,matchProb,e,↓reduceIte,mul_zero]
    exact pos_draw hu half v b a _ fun _ => mark_nonneg _ _
  | step t q s ih =>
    obtain ⟨h,l,k,_,w⟩ := v
    rw [step_E _ _ _ _ _ (mark z)]
    let C := (1-29*P/4)*matchProb (Route.step t q s).parity b z
    have const : E (outcome t b) (fun _ => C) = C := by
      rw [E_out];unfold correct present;ring
    change C ≤ _
    rw [← const]
    apply (pos_outcome (weaken h hu.le half) b).mono
    intro x
    rw [E_flip]
    have j := mul_le_mul_of_nonneg_right (ih w b (combine a x)) (show 0 ≤ 1-q by linarith)
    have m := mul_le_mul_of_nonneg_right (ih w (!b) (combine a x)) (hu.le.trans l)
    refine le_trans (le_of_eq ?_) (add_le_add j m)
    unfold C
    cases b <;> cases z <;> simp [Route.parity,matchProb] <;> ring

end ShortTBR
