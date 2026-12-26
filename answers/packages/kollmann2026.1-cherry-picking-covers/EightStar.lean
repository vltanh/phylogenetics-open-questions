import UniformLower

namespace CherryPickingCovers
open Finset

/-- Two complementary four-label paths, with each extra taxon reduced into 0
first, followed by four sequences aimed at the four extra taxa. -/
def eightSequences : List (List Step) :=
  [[(4,0),(5,0),(6,0),(7,0),(0,1),(1,2),(2,3)],
   [(4,0),(5,0),(6,0),(7,0),(2,0),(0,3),(3,1)],
   [(0,4),(1,4),(2,4),(3,4),(5,4),(6,4),(7,4)],
   [(0,5),(1,5),(2,5),(3,5),(4,5),(6,5),(7,5)],
   [(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(7,6)],
   [(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7)]]

def validTest (H : Hierarchy) : Taxa → List Step → Bool
  | D,[]=>decide (D.card=1)
  | D,(x,y)::s=>decide (Cherry H D x y) && validTest H (D.erase x) s

theorem validTest_iff (H D s) : validTest H D s=true ↔ Valid H D s := by
  induction s generalizing D with
  | nil =>
    simp only [validTest,decide_eq_true_eq];exact ⟨Valid.stop,fun h=>by cases h;assumption⟩
  | cons e s ih =>
    obtain ⟨x,y⟩:=e
    simp only [validTest,Bool.and_eq_true,decide_eq_true_eq,ih]
    exact ⟨fun ⟨c,t⟩=>.pick c t,fun h=>by cases h;exact ⟨‹_›,‹_›⟩⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem finite_upper : ∀ A∈(range 8).powerset,
    A.card≤1 ∨ ∃ s∈eightSequences,within s A+1=A.card := by decide +kernel

theorem star_eight_upper : Cover ∅ (range 8) (demands (range 8)) 6 := by
  have ok : ∀ s∈eightSequences, validTest ∅ (range 8) s=true := by decide +kernel
  refine ⟨eightSequences,by decide,fun s m=>(validTest_iff ..).mp (ok s m),?_⟩
  intro A am
  obtain ⟨sub,many⟩:=mem_filter.mp am
  have inc:=mem_powerset.mp sub
  obtain ⟨s,m,good⟩:=(finite_upper A sub).resolve_left (by omega)
  have eq:=(reduces_iff ((validTest_iff ..).mp (ok s m)) A (card_pos.mp (by omega)) inc).mpr good
  exact ⟨s,m,by simpa [inter_eq_left.mpr inc] using eq.le⟩

end CherryPickingCovers
