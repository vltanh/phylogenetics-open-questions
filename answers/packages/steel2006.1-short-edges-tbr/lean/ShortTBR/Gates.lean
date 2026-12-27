module
public import ShortTBR.Front
@[expose] public noncomputable section
namespace ShortTBR
open scoped Classical
open Finset

variable {u P : ℝ} {r : Route} {c : Cut}

def before (z : Both × Both) := conflict z.1.1 z.2.1
def after (z : Both × Both) := conflict z.1.2 z.2.2

theorem true_cost (hu : 0 < u) (hp : P ≤ 1/96) (v : c.valid u P) :
    E (joint c false) before ≤ 441*P^2/32 := by
  have a := root_error hu hp v.2.2.1 false .both
  have b := root_error hu hp v.2.2.2.1 false .both
  calc
    _ ≤ E (joint c false) (fun z => mark true z.1.1+mark true z.2.1) := by
      apply (pos_joint hu (by linarith) v false).mono
      rintro ⟨⟨i,x⟩,⟨j,y⟩⟩
      cases i <;> cases j <;> norm_num [before,conflict,mark,single]
    _ ≤ _ := by
      rw [E_add,E_joint,E_joint]
      simp only [draw_const]
      simp only [Bool.not_false] at a b
      linarith

theorem new_cost (hu : 0 < u) (hp : P ≤ 1/96) (v : c.valid u P) (b : Bool) :
    (1-29*P/2) * (if b then 1-c.parity else c.parity) ≤ E (joint c b) after := by
  have half : P ≤ 1/2 := by linarith
  have p := v.1.trans v.2.1
  have h : 0 ≤ 1-29*P/4 := by linarith
  have nn (t : Route) (w : t.valid u P) (i j : Bool) :
      0 ≤ matchProb t.parity i j := by
    obtain ⟨l,m,_⟩ := parity_bounds hu half w
    unfold matchProb
    split <;> linarith
  let both (x y : Bool) (z : Both × Both) := mark x z.1.2 * mark y z.2.2
  have bd (x y : Bool) :
      (1-29*P/2) * (matchProb c.left.parity false x * matchProb c.right.parity b y)
        ≤ E (joint c b) (both x y) := by
    have l := nn _ v.2.2.1 false x
    have r := nn _ v.2.2.2.1 b y
    have a := front_lower hu hp p v.2.2.1 false x .both
    have g := front_lower hu hp p v.2.2.2.1 b y .both
    unfold both
    rw [joint_prod _ _ (fun z => mark x z.2) (fun z => mark y z.2)]
    apply le_trans _ (mul_le_mul a g (mul_nonneg h r) ((mul_nonneg h l).trans a))
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg P]) (mul_nonneg l r)
  have i := add_le_add (bd false true) (bd true false)
  rw [← E_add] at i
  have e : after = fun z => both false true z + both true false z := by
    funext z
    obtain ⟨⟨_,x⟩,⟨_,y⟩⟩ := z
    cases x <;> cases y <;> norm_num [after,conflict,both,mark,single]
  rw [e]
  apply le_trans (le_of_eq ?_) i
  cases b <;> simp [matchProb,Cut.parity] <;> ring

end ShortTBR
