module

public import GTRQuarnets.Expansion
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets
open Finset

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi psi : Mode d → X → ℝ}


namespace Population
variable {S : Population X Y Ω} (h : stationaryBasis pi phi) (k : stationaryBasis pi psi)
  (g : S.diagonal pi phi) (f : S.diagonal pi psi)

include h k g f

theorem star_change (a b c : Y)
    (old : StarTest (productMoment pi phi) (S.tri phi a b c)) :
    StarTest (productMoment pi psi) (S.tri psi a b c) := by
  let L := S.tri phi a b c
  let R := S.tri psi a b c
  have arms (i j : Mode d) (nz : coeff pi phi (psi j) i ≠ 0) :
      recoverLeft L i = recoverLeft R j ∧ recoverRight L i = recoverRight R j ∧
      recoverLast L i = recoverLast R j := by
    have p := common_pair h k g f i j nz
    have ab : L i i 0 = R j j 0 := by
      simpa only [L,R,tri,pair,h.2.2.1,k.2.2.1,mul_one] using congrFun (congrFun p a) b
    have bc : L 0 i i = R 0 j j := by
      simpa only [L,R,tri,pair,h.2.2.1,k.2.2.1,mul_one] using congrFun (congrFun p b) c
    have ac : L i 0 i = R j 0 j := by
      simpa only [L,R,tri,pair,h.2.2.1,k.2.2.1,mul_one] using congrFun (congrFun p a) c
    simp only [recoverLeft, recoverRight, recoverLast, ab, bc, ac, and_self]
  intro i j l
  change S.moment a b c (psi i) (psi j) (psi l) =
    (recoverLeft R i * recoverRight R j * recoverLast R l) *
      product pi (psi i) (psi j) (psi l)
  apply (S.moment_expands h _ _ _ _ _).1.transport (product_expands h _ _).1
  intro x hx
  rw [← (arms x i hx).1]
  apply (S.moment_expands h _ _ _ _ _).2.1.transport (product_expands h _ _).2.1
  intro y hy
  rw [← (arms y j hy).2.1]
  apply (S.moment_expands h _ _ _ _ _).2.2.transport (product_expands h _ _).2.2
  intro z hz
  rw [← (arms z l hz).2.2]
  exact old x y z

theorem detects_change (a b c : Y) :
    S.detects pi phi a b c ↔ S.detects pi psi a b c :=
  not_congr ⟨star_change h k g f a b c, star_change k h f g a b c⟩

omit h k g f in
theorem edge_eval (h : stationaryBasis pi phi) (a b c e : Y)
    (old : EdgeTest (S.four phi a b c e)) (x y z t : X → ℝ) :
    S.joint a b c e x y z t =
    ∑ i, S.moment a b c x y (phi i) * S.moment a c e (phi i) z t / S.pair phi i a c := by
  apply (S.joint_expands h a b c e y z t).1.extend
    (.sum fun i => (((S.moment_expands h a b c y (phi i)).1).mul _).div _)
  intro i
  apply (S.joint_expands h a b c e (phi i) z t).2.1.extend
    (.sum fun j => (((S.moment_expands h a b c (phi i) (phi j)).2.1).mul _).div _)
  intro j
  apply (S.joint_expands h a b c e (phi i) (phi j) t).2.2.1.extend
    (.sum fun l => (((S.moment_expands h a c e (phi l) t).2.1).times _).div _)
  intro l
  apply (S.joint_expands h a b c e (phi i) (phi j) (phi l)).2.2.2.extend
    (.sum fun m => (((S.moment_expands h a c e (phi m) (phi l)).2.2).times _).div _)
  intro m
  simpa only [joint, moment, pair, four, h.2.2.1, mul_one] using old i j l m

theorem edge_change (a b c e : Y) (old : EdgeTest (S.four phi a b c e)) :
    EdgeTest (S.four psi a b c e) := by
  intro i j l m
  have eq := edge_eval h a b c e old (psi i) (psi j) (psi l) (psi m)
  have trans := (S.moment_expands h a b c (psi i) (psi j)).2.2.contraction
    (S.moment_expands k a c e (psi l) (psi m)).1
    (u := fun x => S.pair phi x a c) (v := fun x => S.pair psi x a c)
    (fun x y nz => congrFun (congrFun (common_pair h k g f x y nz) a) c)
  simpa only [joint, moment, pair, four, k.2.2.1, mul_one] using eq.trans trans

theorem allows_change (a b c e : Y)
    (old : S.allows pi phi a b c e) : S.allows pi psi a b c e := by
  refine ⟨edge_change h k g f _ _ _ _ old.1, ?_, ?_⟩
  · simp only [← detects_change h k g f]
    exact old.2.1
  · simp only [← detects_change h k g f]
    exact old.2.2

theorem together_change (a b c x y : Y)
    (old : S.together pi phi a b c x y) : S.together pi psi a b c x y := by
  obtain ⟨A,test,hx,hy,out⟩ := old
  refine ⟨A,?_,hx,hy,out⟩
  intro a b c e ha hb hc he ab ce
  exact allows_change h k g f a b c e (test a b c e ha hb hc he ab ce)

end Population

end GTRQuarnets
