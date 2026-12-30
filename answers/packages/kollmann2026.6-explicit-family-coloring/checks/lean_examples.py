"""Execute exact Lean graph searches and row checks in the package environment."""

from pathlib import Path
import subprocess

code = r"""
import ExplicitCover
open ExplicitCover ExplicitCover.Raw

def atom : Network := ⟨1,∅⟩
def twig : Network := ⟨0,{(0,1),(0,2)}⟩
def leaf : ℕ → Network := fun i => ⟨i,∅⟩
def mixed : ℕ → Bool := fun i => i == 1
def ordinary : ℕ → Bool := fun _ => false
def survival : ℕ → Bool := fun _ => true

#guard atom.search ∅ leaf ordinary false 0
#guard atom.search {1} leaf survival true 1
#guard !atom.search {1} leaf ordinary true 0
#guard twig.search {1,2} leaf mixed true 1
#guard !twig.search {1,2} leaf survival false 1
#guard twig.search {1,2} leaf survival true 2

def crown : Network :=
  ⟨0,{(0,1),(0,2),(1,3),(2,3),(1,4),(2,5),(3,6)}⟩
def pickCrown : List Pick := [(6,4),(6,5),(5,4)]
def other : List Pick := [(6,4),(5,6),(4,6)]
#guard crown.verify {4} leaf survival true 1 {pickCrown}
#guard crown.verify {6} leaf survival false 1 {other}
#guard !crown.verify {6} leaf survival true 1 {other}
#guard !crown.verify {4} leaf survival false 1 {pickCrown ++ [(5,4)]}

def wide : Network :=
  ⟨4,{(4,5),(4,6),(4,7),(5,8),(6,8),(7,8),(5,0),(6,1),(7,2),(8,3)}⟩
def star : Network := ⟨4,{(4,0),(4,1),(4,2)}⟩
def nets : ℕ → Network := fun i => if i == 1 then star else wide
def row : List Pick := [(3,0),(3,1),(3,2),(2,0),(1,0)]
#guard wide.verify {1,2} nets mixed true 1 {row}
#guard !wide.verify {1,2} nets mixed true 1 {row.tail}
"""

if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1] / "lean"
    subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                    "--stdin"], input=code, text=True, cwd=path, check=True)
    print("Lean searches, survivor checks and nonbinary replay pass.")
