module
public import Polymorphism.Budgets
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {I : Type} [Fintype I]

def bil (K : I → I → ℝ) (f g : I → ℝ) :=
  ∑ x, ∑ y, f x * g y * K x y

def Positive (K : I → I → ℝ) := ∀ f, 0 ≤ bil K f f

lemma onePos : Positive (fun _ _ : I => (1:ℝ)) := by
  intro f
  simp only [bil,mul_one,← mul_sum,← sum_mul]
  exact mul_self_nonneg _

lemma scalePos {K : I → I → ℝ} (pos : Positive K) (g : I → ℝ) :
    Positive (fun x y => g x * g y * K x y) := by
  intro f
  apply le_trans (pos (fun i => f i * g i))
  exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)

lemma addPos {K J : I → I → ℝ} (pos : Positive K) (pos' : Positive J) :
    Positive (fun x y => K x y + J x y) := by
  intro f
  simpa only [bil,mul_add,sum_add_distrib] using add_nonneg (pos f) (pos' f)

lemma sumPos {T : Type} (s : Finset T) (K : T → I → I → ℝ) (h : ∀ i, Positive (K i)) :
    Positive (fun x y => ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro f; simp [bil]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact addPos (h i) ih

lemma dividePos {K : I → I → ℝ} (pos : Positive K) (s : I → ℝ) (hs : ∀ i, 0 < s i) :
    Positive (fun x y => K x y / (s x + s y)) := by
  classical
  let L := fun x y => K x y / (s x + s y)
  have go : ∀ A : Finset I, ∀ f : I → ℝ, (∀ i, i ∉ A → f i = 0) → 0 ≤ bil L f f := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro f h
      have z : ∀ i, f i = 0 := fun i => h i (by simp)
      simp [bil,z]
    | @insert a A ha ih =>
      intro f h
      let p := s a
      have hp : 0 < p := hs a
      let g := fun i => f i / (s i + p)
      let u := fun i => g i * (s i - p)
      have small : ∀ i, i ∉ A → u i = 0 := by
        intro i hi
        by_cases e : i = a
        · simp [u,e,p]
        have zero := h i (by simp [e,hi])
        simp [u,g,zero]
      have eq : bil L f f = 2 * p * bil K g g + bil L u u := by
        unfold bil
        simp only [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        have hx := hs x
        have hy := hs y
        unfold L u g
        field_simp
        ring
      rw [eq]
      exact add_nonneg (mul_nonneg (by positivity) (pos g)) (ih u small)
  exact fun f => go univ f fun i hi => False.elim (hi (mem_univ i))

lemma featurePos {T : Type} [DecidableEq T] {K : I → I → ℝ} (pos : Positive K)
    (F : I → Finset T) :
    Positive (fun x y => ((F x ∩ F y).card : ℝ) * K x y) := by
  let U := univ.biUnion F
  let w := fun (a : T) x => if a ∈ F x then (1:ℝ) else 0
  have eq (x y : I) : ((F x ∩ F y).card : ℝ) * K x y =
      ∑ a ∈ U, w a x * w a y * K x y := by
    have e : U.filter (fun a => a ∈ F x ∩ F y) = F x ∩ F y := by
      rw [filter_mem_eq_inter]
      apply inter_eq_right.mpr
      exact fun a ha => mem_biUnion.mpr ⟨x,mem_univ _,(mem_inter.mp ha).1⟩
    rw [← sum_mul]
    congr 1
    calc
      _ = ∑ _a ∈ U.filter (fun a => a ∈ F x ∩ F y), (1:ℝ) := by rw [e]; simp
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases ax : a ∈ F x <;> by_cases ay : a ∈ F y <;> simp [ax,ay,w]
  simp_rw [eq]
  exact sumPos U _ (fun a => scalePos pos (w a))

lemma limitPos (K : ℕ → I → I → ℝ) (L : I → I → ℝ) (pos : ∀ n, Positive (K n))
    (lim : ∀ x y, Tendsto (fun n => K n x y) atTop (𝓝 (L x y))) : Positive L := by
  intro f
  have h : Tendsto (fun n => bil (K n) f f) atTop (𝓝 (bil L f f)) := by
    exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      (lim x y).const_mul _
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h (Eventually.of_forall fun n => pos n f)

end Polymorphism
