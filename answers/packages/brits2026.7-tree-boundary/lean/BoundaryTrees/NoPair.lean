module

public import BoundaryTrees.LocalQuad

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

omit [Fintype X] in
lemma singleton_zero (x : X) : singletonLabel x 0 = 0 := by
  funext u
  simp [singletonLabel]

lemma quartet_witness {A B a b x w y z : ℝ}
    (ha : 0 < a) (i : a < 1) (hb : 0 < b) (j : b < 1) (u : 0 < A) (v : 0 < B)
    (hx : 0 < x) (hw : 0 < w) (hy : 0 < y) (hz : 0 < z) :
    let s := (A*b+B*a) * (x*w*y*z)
    ¬ (s = a * (x*w) * ((A*(a*b)+B) * (y*z)) ∨
       s = a*b * (x*y) * ((A*a+B*b) * (w*z)) ∨
       s = (A+B*(a*b)) * (x*z) * (b*(w*y))) := by
  let m := x*w*y*z
  have hm : 0 < m := by unfold m;positivity
  obtain ⟨_,_,_,f,g,k⟩ := Proof.two_nonidentity_backbone_obstruction a b A B ha i hb j u v
  have c₁ := mul_lt_mul_of_pos_right f hm
  have c₂ := mul_lt_mul_of_pos_right g hm
  have c₃ := mul_lt_mul_of_pos_right k hm
  simp only [quartetTotal,quartetProducts,m] at c₁ c₂ c₃
  dsimp only
  rintro (h|h|h)
  · linarith only [c₁,h]
  · linarith only [c₃,h]
  linarith only [c₂,h]

lemma no_pair {Q : Signal X} {L : X → Spectrum} (u : Four C x w y z)
    (d : b.active D) (k : ∀ x, positiveNormalized (L x))
    (e : ∀ g : X → Character, (∑ x, g x) = 0 → C.sparse g → Q g = b.core g * ∏ x, L x (g x))
    (v : b.seg (pre C w) p < 1) (v' : b.seg (pre C w)ᶜ p < 1) :
    ¬ witnessed Q x w y z p := by
  let a := b.seg (pre C w)
  let c := b.seg (pre C w)ᶜ
  have m (p q r t) (n : p+q+r+t = (0 : Character)) :
      Q (quad x w y z p q r t) =
      (b.A t * (a (q+r) * c r) + b.B t * (a p * c (p+q))) *
      (L x p * L w q * L y r * L z t) := by
    rw [e _ (by simp only [quad,Pi.add_apply,sum_add_distrib,sum_single,mem_univ,ite_true,n])
      (u.sparse _ _ _ _),u.core,u.external _ k]
  have f := m p p p p (by simp)
  have f₁ := m p p 0 0 (by simp)
  have f₂ := m 0 0 p p (by simp)
  have f₃ := m p 0 p 0 (by simp)
  have f₄ := m 0 p 0 p (by simp)
  have f₅ := m p 0 0 p (by simp)
  have f₆ := m 0 p p 0 (by simp)
  have ax : a 0 = 1 := (d.norm _).1
  have cx : c 0 = 1 := (d.norm _).1
  have l (x) := (k x).1
  have dec (s) : b.A 0 * s + b.B 0 * s = s := by rw [← add_mul,d.base.share,one_mul]
  simp only [quad,singleton_zero,add_zero,zero_add,twice,ax,cx,l,one_mul,mul_one,dec] at f f₁ f₂ f₃ f₄ f₅ f₆
  rw [witnessed]
  simp only [pair,← add_assoc,f,f₁,f₂,f₃,f₄,f₅,f₆]
  exact quartet_witness ((d.norm _).2 _) v ((d.norm _).2 _) v'
    (d.base.posA _) (d.base.posB _) ((k _).2 _) ((k _).2 _) ((k _).2 _) ((k _).2 _)

end
end BoundaryTrees
