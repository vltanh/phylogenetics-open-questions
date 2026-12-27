module

public import QuintetIdeals.Defs

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial


abbrev Affine := MvPolynomial (Fin 15) ℂ

/-- The coordinate order is a,b,c,d,f,k,e,g,h,ℓ₁,...,ℓ₆. -/
def lift : Observed →+* Affine :=
  eval₂Hom C ![X 0,X 1,X 2,X 3,X 4,X 5]

def project (e g h : Observed) : Affine →+* Observed :=
  eval₂Hom C ![a,b,c,d,f,k,e,g,h,0,0,0,0,0,0]

def graph04 := project (b*(a+c)-d) (b*(f+a)-d) (a+(b^2+b+1)*(d-a))

def graph5 := project (b*(a+c)-d) ((b^2+b+1)*d-(b^2+b)*a) (b*(f+a)-d)

/-- Kernel in affine coordinates, including the coordinates eliminated by the graph. -/
def isFullIdeal (m : Observed →+* Parameters) (num : Observed) (ρ : Affine →+* Observed) :
    Prop :=
  ∃ F : Observed, s * F = num ∧ ¬ s ∣ F ∧ Irreducible F ∧
    RingHom.ker (m.comp ρ) = Ideal.span (Set.range (fun j => X j - lift (ρ (X j))) ∪ {lift F})


def graphSpan (ρ : Affine →+* Observed) (F : Observed) : Ideal Affine :=
  Ideal.span (Set.range (fun j => X j - lift (ρ (X j))) ∪ {lift F})

end QuintetIdeals
