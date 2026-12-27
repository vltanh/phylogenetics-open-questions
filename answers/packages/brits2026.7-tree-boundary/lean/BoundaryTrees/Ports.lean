module

public import BoundaryTrees.Mixture

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} {N M : Network X} {B : Block X} {D : Law} {p : Bool}
    {c : N.Core} {r : X → Character}

lemma diverse.ne (z : diverse r) : r ≠ 0 := by
  obtain ⟨x,hx,_⟩ := z 0 0
  exact fun e => hx (by rw [e];rfl)

lemma diverse.outside [DecidableEq X] (z : diverse r) (S : Finset (Finset X)) : outside S r := by
  intro s _ d e
  obtain ⟨x,u,v⟩ := z d 0
  rw [← e,atom] at u v
  split at u
  · exact u rfl
  split at v
  · contradiction
  exact v rfl

lemma uncarried {b : Setting B} (h : ¬carried B.port r) : b.score r = 0 := by
  unfold Setting.score
  exact sum_eq_zero (fun d _ => ite_eq_right (fun e => h ⟨d,e⟩))

lemma sole (z : diverse r) (m : N.separated)
    {i j : Fin N.count} (a : carried (N.block i).port r) (b : carried (N.block j).port r) :
    i = j := by
  by_contra ne
  obtain ⟨x,y,d⟩ := m i j ne
  obtain ⟨u,f⟩ := a
  obtain ⟨v,w⟩ := b
  obtain ⟨t,h,k⟩ := z (u x) (v y)
  rcases d t with e|e
  · exact h (by rw [← f,Function.comp_apply,e])
  exact k (by rw [← w,Function.comp_apply,e])

lemma sole_score (z : diverse r) (m : N.separated)
    {i : Fin N.count} (a : carried (N.block i).port r) (c : N.Core) :
    N.score c r = (c i).score r := by
  rw [Network.score,sum_eq_single_of_mem i (mem_univ _)]
  intro j _ ne
  exact uncarried (fun b => ne (sole z m b a))

variable [Fintype X]

lemma kernel_ports {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : X → Y) (d : Y → Character) (g : X → Character) :
    kernel d (groupSum P g) = kernel (d ∘ P) g := by
  unfold kernel groupSum
  simp only [chi_sum]
  rw [← prod_fiberwise univ P (fun x => chi ((d ∘ P) x) (g x))]
  refine prod_congr rfl (fun y _ => prod_congr rfl (fun x hx => ?_))
  rw [Function.comp_apply,(mem_filter.mp hx).2]

variable [DecidableEq X]

lemma Setting.score_eq (b : Setting B) (r : X → Character) :
    index (fun g => b.table (groupSum B.port g)) r = b.score r := by
  classical
  have eq : (fun g => Real.log (b.table (groupSum B.port g))) =
      fun g => ∑ d, kernel (d ∘ B.port) g * index b.table d := by
    funext g
    simpa only [index,kernel_ports] using (Proof.invert (fun x => Real.log (b.table x))
      (groupSum B.port g)).symm
  change walsh _ r = _
  rw [eq,walsh_sum univ (fun d g => kernel (d ∘ B.port) g * index b.table d)]
  simp only [walsh_kernel,score]
  refine sum_congr rfl (fun d _ => ?_)
  by_cases m : d ∘ B.port = r
  · simp [m]
  simp [m,Ne.symm m]

/-- `lem:score` Each coefficient is a sum of local coefficients over port labelings
that induce the requested taxon labeling. -/
theorem Proof.scores {X : Type} [Fintype X] [DecidableEq X] (N : Network X)
    (D : Law) (p : Bool) (c : N.Core) (v : N.valid D p c) (r : X → Character) :
    index (N.core c) r = N.score c r := by
  have e : (fun g => Real.log (N.core c g)) =
      (fun g => ∑ i, Real.log ((c i).table (groupSum (N.block i).port g))) := by
    funext g
    exact Real.log_prod (fun i _ => ((v i).healthy_table.2 _).ne')
  rw [index,e,walsh_sum univ (fun i g => Real.log ((c i).table (groupSum (N.block i).port g)))]
  exact sum_congr rfl (fun i _ => (c i).score_eq r)

end
end BoundaryTrees
