module
public import GuideSP.Defs
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {G A I : Type}

structure Frame (G A I : Type) where
  guide : G
  slot : I → List A
  letter : I → A

def visible (b : G) (g : A) (s : List (G × A)) :=
  s.filter (fun z => decide (z ≠ (b,g)))

def view (i : I) (s : List (G × (I → A))) :=
  s.map (fun z => (z.1,z.2 i))

def privateSlot (b : G) (g : A) (rows : List I) (slot : I → List A) :
    List (G × (I → A)) :=
  rows.flatMap fun i => (slot i).map fun a => (b,fun j => if i = j then a else g)

def merged (b : G) (g : A) (rows : List I) (T : List (Frame G A I)) :=
  T.flatMap fun t => privateSlot b g rows t.slot ++ [(t.guide,t.letter)]

def extension (b : G) (i : I) (T : List (Frame G A I)) :=
  T.flatMap fun t => (t.slot i).map (fun a => (b,a)) ++ [(t.guide,t.letter i)]

end GuideSP
