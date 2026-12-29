module

public import SequenceML.Fixture

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


lemma unary (N : Network v) (d : Design v P) (w : Settings v) (i : Fin v) (p : Vertex v)
    (V : Law n v) (H : State n v) (tr : Trace n) (b : Block n)
    (e : N.parents i = .single p) (f : H i.castSucc = [b]) :
    step N d w i V H tr = V (push (clear H i) p [b])
      ((b,(d.clock i p).speed*w.duration i p)::tr) := by
  simp [step,e,f,send,finiteEdge,mergers,mergeHead,stopEdge,count,survival,segment]

def first : State 3 6 := push (clear (initial origins) 0) 4 [leaf 0]
def second : State 3 6 := push (clear first 1) 3 [leaf 1]
def third : State 3 6 := push (clear second 2) 5 [leaf 2]

def lead (d : Design 6 P) (w : Settings 6) : Trace 3 :=
  [(leaf 2,(d.clock 2 5).speed*w.duration 2 5),
   (leaf 1,(d.clock 1 3).speed*w.duration 1 3),
   (leaf 0,(d.clock 0 4).speed*w.duration 0 4)]

def endLaw (d : Design 6 P) (w : Settings 6) (o : Alignment 3 s) :=
  step trio d w 4 (step trio d w 5 (finalLaw d.root o))

lemma effect (d : Design 6 P) (w : Settings 6) (V : Law 3 6) (i : Fin 6)
    (h : trio.parents i = .single 6) (g : ℝ) :
    step trio d (adjust w g) i V = step trio d w i V := by
  funext H tr
  simp [step,h,send,adjust]

lemma initial_trio (d : Design 6 P) (w : Settings 6) (o : Alignment 3 s) (g : ℝ) :
    hybrid d w o g =
      step trio d (adjust w g) 3 (endLaw d w o) third (lead d w) := by
  rw [hybrid,likelihood,show schedule 6 = [0,1,2,3,4,5] by rfl]
  simp only [List.foldr_cons,List.foldr_nil]
  rw [effect _ _ _ 5 rfl,effect _ _ _ 4 rfl,unary _ _ _ 0 4 _ _ _ (leaf 0) rfl rfl,
    unary _ _ _ 1 3 _ _ _ (leaf 1) rfl rfl,unary _ _ _ 2 5 _ _ _ (leaf 2) rfl rfl]
  rfl

/-- `lem:hybrid` The hybrid-tip network with one arriving lineage mixes the two full alignment likelihoods. -/
theorem Proof.trio_mixture {s : ℕ} {P : Type} (d : Design 6 P) (w : Settings 6)
    (o : Alignment 3 s) (g : ℝ) :
    hybrid d w o g = g*hybrid d w o 1 + (1-g)*hybrid d w o 0 := by
  have e : trio.parents 3 = .pair 4 5 := rfl
  have u : third (Fin.castSucc (3:Fin 6)) = [leaf 1] := rfl
  simp only [initial_trio,step,e,u,route,adjust,send,one_mul,zero_mul,sub_self,
    sub_zero,add_zero,zero_add]

/-- `thm:paired` Swapped and unequal endpoint likelihoods identify the shared inheritance fraction by an exact likelihood gap. -/
theorem Proof.paired_fit {s t : ℕ} {P : Type} (d : Design 6 P) (w : Settings 6)
    (o : Alignment 3 s) (u : Alignment 3 t)
    (h : hybrid d w o 1 = hybrid d w u 0) (k : hybrid d w o 0 = hybrid d w u 1)
    (e : hybrid d w o 1 ≠ hybrid d w o 0) (g : ℝ) :
    let L := fun p => hybrid d w o p * hybrid d w u p
    L (1/2) - L g = (g - 1/2)^2 * (hybrid d w o 1 - hybrid d w o 0)^2 ∧
      (g ≠ 1/2 → L g < L (1/2)) := by
  dsimp only
  have a : hybrid d w o (1/2)*hybrid d w u (1/2) - hybrid d w o g*hybrid d w u g =
      (g - 1/2)^2 * (hybrid d w o 1 - hybrid d w o 0)^2 := by
    rw [Proof.trio_mixture _ _ _ (1/2),Proof.trio_mixture _ _ u (1/2),
      Proof.trio_mixture _ _ _ g,Proof.trio_mixture _ _ u g,← h,← k]
    ring
  refine ⟨a,fun r => sub_pos.mp ?_⟩
  rw [a]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr r)) (sq_pos_of_ne_zero (sub_ne_zero.mpr e))

end
end SequenceML
