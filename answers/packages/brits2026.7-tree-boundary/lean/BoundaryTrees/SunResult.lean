module

public import BoundaryTrees.Sun

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {D : Law}

def sunChannel (s : Finset Taxon) :=
  if s = lower ∨ s = upper then kim (1/2) 1
  else if s = ({0,1,2,3} : Finset Taxon) then kim (5/16) (1/4)
  else halfOn tips s

lemma sun_eff : (fun h => half h * kim (5/8) (1/2) h) = kim (5/16) (1/4) := by
  funext h
  by_cases n : h = 0
  · norm_num [half,kim,n]
  by_cases k : h = (0,1) <;> norm_num [half,kim,n,k]

lemma sun_joined : sunLayout.joined (fun _ => sunData) (halfOn tips)
    (fun _ => sun.edge) = sunChannel := by
  have l : canonical 4 (sun.left sun.edge) = lower := by decide
  have r : canonical 4 (sun.right sun.edge) = upper := by decide
  have z : canonical 4 sun.hub = ({0,1,2,3} : Finset Taxon) := by decide
  funext s h
  change halfOn tips s h * (∏ _ : Fin 1, sunData.insert 4 sun.edge s h) = _
  rw [Fin.prod_univ_succ]
  simp only [univ_eq_empty,prod_empty,mul_one,CycleData.insert,sun_connectors.1,
    sun_connectors.2.1,sun_connectors.2.2,atCut,l,r,z]
  by_cases f : s = lower
  · subst s
    simp [sunChannel,halfOn,identity,show lower ∉ tips by decide,
      show upper ≠ lower by decide,show ({0,1,2,3} : Finset Taxon) ≠ lower by decide]
  by_cases g : s = upper
  · subst s
    simp [sunChannel,halfOn,identity,show upper ∉ tips by decide,
      show lower ≠ upper by decide,show ({0,1,2,3} : Finset Taxon) ≠ upper by decide]
  by_cases m : s = ({0,1,2,3} : Finset Taxon)
  · have i : s ∈ tips := by rw [m];decide
    rw [sunChannel,ite_eq_right (not_or.mpr ⟨f,g⟩),ite_eq_left m,← sun_eff]
    simp [identity,Ne.symm f,Ne.symm g,halfOn,i,m.symm]
  simp [sunChannel,f,Ne.symm f,g,Ne.symm g,m,Ne.symm m,identity]

lemma sun_ok (z : D.strict = false) (m : D.model ≠ .JC) (s) : D.accepts (sunChannel s) := by
  unfold sunChannel halfOn
  split
  · exact kim_ok z m (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · exact kim_ok z m (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  split
  · exact half_ok D
  exact Law.accept_id z

lemma ex_signal (o : Taxon) (H : Layout Taxon o) (f : H.count = 1)
    (c : H.Data) (a : Finset Taxon → Spectrum) (g : Taxon → Character) :
    H.signal c a g = extend one H.base.sides a g *
      (c ⟨0,by omega⟩).core (balance o g) := by
  have m : Subsingleton (Fin H.count) := by rw [f];infer_instance
  rw [Layout.signal,prod_eq_single_of_mem ⟨0,by omega⟩ (mem_univ _)
    (fun j _ n => False.elim (n (Subsingleton.elim _ _)))]

lemma sun_signal : sunLayout.signal (fun _ => sunData) (halfOn tips) = exampleSignal sunData tips :=
  funext fun g => ex_signal 4 sunLayout rfl _ _ g

end
end BoundaryTrees
