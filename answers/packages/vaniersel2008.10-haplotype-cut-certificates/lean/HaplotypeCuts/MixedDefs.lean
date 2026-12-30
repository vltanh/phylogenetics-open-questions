module

public import HaplotypeCuts.GreedyDefs
public import HaplotypeCuts.TableDefs

@[expose] public section

namespace HaplotypeCuts

variable {J E : Type*} [Fintype J] [Fintype E]

def polymorphic (g : E → Genotype J) := Finset.univ.filter fun e => ∃ j, g e j = 2

def fixedRows (g : E → Genotype J) :=
  (Finset.univ.filter fun e => ¬ ∃ j, g e j = 2).image fun e => firstHaplotype (g e)

def usable (T : Vertices J) (f : Genotype J) :=
  T.filter fun x => blend x (otherHaplotype f x) = f

def residualRows (g : E → Genotype J) :=
  (polymorphic g).filter fun e => ¬ (usable (fixedRows g) (g e)).Nonempty

def extra (pick : Pick (Haplotype J)) (T : Vertices J) (f : Genotype J) :=
  if h : (usable T f).Nonempty then otherHaplotype f (pick (usable T f) h).val
  else firstHaplotype f

def mixed [LinearOrder E] (pick : Pick (Haplotype J)) (g : E → Genotype J) :=
  let C := residualRows g
  let T := fixedRows g
  T ∪ ((polymorphic g) \ C).image (fun e => extra pick T (g e)) ∪
    (greedy g C).haplotypes

end HaplotypeCuts
