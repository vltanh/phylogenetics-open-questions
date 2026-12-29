module

public import BoundaryTrees.Walsh

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}

@[simp] lemma atom_zero (s : Finset X) : atom s 0 = 0 := by funext x; simp [atom]

lemma atom_ne (a : s.Nonempty) (b : d ≠ 0) : atom s d ≠ 0 := by
  obtain ⟨x,hx⟩ := a
  intro e
  exact b (by simpa [atom,hx] using congrFun e x)

lemma atom_eq (a : s.Nonempty) (b : d ≠ 0) :
    atom s d = atom t e ↔ s = t ∧ d = e := by
  refine ⟨fun u => ?_,fun ⟨eq,ed⟩ => by rw [eq,ed]⟩
  have sub : s ⊆ t := by
    intro x hx
    by_contra ny
    exact b (by simpa [atom,hx,ny] using congrFun u x)
  obtain ⟨x,hx⟩ := a
  have hde : d = e := by simpa [atom,hx,sub hx] using congrFun u x
  subst e
  refine ⟨Subset.antisymm sub ?_,rfl⟩
  intro y hy
  by_contra ny
  exact b (by simpa [atom,hy,ny] using (congrFun u y).symm)

omit [DecidableEq X] in
lemma chi_sum (s : Finset X) (g : X → Character) (d : Character) :
    chi d (∑ x ∈ s, g x) = ∏ x ∈ s, chi d (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s n ih => rw [sum_insert n,prod_insert n,chi_add,ih]

variable [Fintype X]

lemma atom_kernel (s : Finset X) (d : Character) (g : X → Character) :
    kernel (atom s d) g = chi d (∑ x ∈ s, g x) := by
  rw [kernel,chi_sum]
  conv => rhs;rw [show s = univ.filter (fun x => x ∈ s) by ext; simp, prod_filter]
  exact prod_congr rfl (fun i _ => by by_cases h : i ∈ s <;> simp [atom,h])

lemma index_factor (s : Finset X) (f : Spectrum) (r : X → Character) :
    index (factor s f) r =
    ∑ d, if r = atom s d then coefficient (fun h => Real.log (f h)) d else 0 := by
  let v := coefficient (fun h => Real.log (f h))
  have expan : (fun g => Real.log (factor s f g)) = fun g => ∑ d, kernel (atom s d) g * v d := by
    funext g
    simp only [atom_kernel,v,single_inverse,factor]
  unfold index
  rw [expan,walsh_sum univ (fun d g => kernel (atom s d) g * v d)]
  simp only [walsh_kernel,v]

lemma index_atom (a : s.Nonempty) (b : d ≠ 0) (t : Finset X) (f : Spectrum) :
    index (factor t f) (atom s d) =
    if s = t then coefficient (fun h => Real.log (f h)) d else 0 := by
  rw [index_factor]
  simp only [atom_eq a b]
  by_cases h : s = t <;> simp [h]

lemma index_outside (t : Finset X) (f : Spectrum) (k : ∀ d, atom t d ≠ r) :
    index (factor t f) r = 0 := by
  rw [index_factor]
  exact sum_eq_zero (fun d _ => ite_eq_right (Ne.symm (k d)))

omit [DecidableEq X] [Fintype X] in
lemma healthy.extend (u : healthy U) (S : Finset (Finset X)) (h : ∀ s ∈ S, positiveNormalized (a s)) :
    healthy (extend U S a) := by
  refine ⟨?_,fun g => mul_pos (u.2 g) (prod_pos (fun s hs => (h s hs).2 _))⟩
  rw [BoundaryTrees.extend,u.1,one_mul]
  exact prod_eq_one (fun i hi => by simp [factor,(h i hi).1])

lemma index_extend (u : healthy U) (S : Finset (Finset X)) (h : ∀ s ∈ S, positiveNormalized (a s))
    (r : X → Character) :
    index (extend U S a) r = index U r + ∑ s ∈ S, index (factor s (a s)) r := by
  have e : (fun g => Real.log (extend U S a g)) =
      fun g => Real.log (U g) + ∑ s ∈ S, Real.log (factor s (a s) g) := by
    funext g
    have z (s) (hs : s ∈ S) : 0 < factor s (a s) g := (h s hs).2 _
    rw [extend,Real.log_mul (u.2 _).ne' (prod_pos z).ne',Real.log_prod (fun s hs => (z s hs).ne')]
  unfold index
  rw [e,walsh_add,walsh_sum S (fun s g => Real.log (factor s (a s) g))]

end
end BoundaryTrees
