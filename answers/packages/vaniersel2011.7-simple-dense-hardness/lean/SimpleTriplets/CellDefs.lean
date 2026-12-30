module

public import SimpleTriplets.ReductionDefs
import all SimpleTriplets.Defs

@[expose] public section

namespace SimpleTriplets
open Finset

def ambiguous (X : Taxa) (T : Profile) : Finset Taxa :=
  (X.powersetCard 3).filter (fun S => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (S,x) ∈ T ∧ (S,y) ∈ T)

def crowded (H : Finset Taxa) (S : Taxa) : Finset Taxa :=
  H.filter (fun U => 2 ≤ (U ∩ S).card)

def ClosedBy (H : Finset Taxa) (S : Taxa) :=
  ∀ z ∉ S, ∃ D ∈ H, S ⊆ D ∧ z ∉ D

structure Division (S A B : Taxa) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  apart : Disjoint A B
  eq : A ∪ B = S

def Across (H : Finset Taxa) (A B C : Taxa) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, ({x,y,z} : Taxa) ∈ H

def transversal (A B C : Taxa) :=
  ((A ×ˢ B) ×ˢ C).image fun p => ({p.1.1,p.1.2,p.2} : Taxa)

end SimpleTriplets
