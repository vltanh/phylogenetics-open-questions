module
public import PendantKernel.SharpFiveValue
@[expose] public section
namespace PendantKernel

def fiveTaxa (r : Nat) : Finset Nat := insert r (Finset.range 4)

def fiveQuartets (r : Nat) : Finset (Finset Nat) :=
  {{0,1,2,3},{0,1,2,r},{0,1,3,r},{0,2,3,r},{1,2,3,r}}

theorem fiveQuartets_eq (r : Nat) (hr : 4 ≤ r) : (fiveTaxa r).powersetCard 4 = fiveQuartets r := by
  classical
  have r0 : r ≠ 0 := by omega
  have r1 : r ≠ 1 := by omega
  have r2 : r ≠ 2 := by omega
  have r3 : r ≠ 3 := by omega
  have notin : r ∉ Finset.range 4 := by simp only [Finset.mem_range]; omega
  have card : (fiveTaxa r).card = 5 := by rw [fiveTaxa,Finset.card_insert_of_notMem notin]; rfl
  have range4 : Finset.range 4 = ({0,1,2,3} : Finset Nat) := by decide +kernel
  ext q
  constructor
  · intro hq
    obtain ⟨sub,qcard⟩ := Finset.mem_powersetCard.mp hq
    have comp : (fiveTaxa r\q).card = 1 := by rw [Finset.card_sdiff_of_subset sub,card,qcard]
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp comp
    have zmem : z ∈ fiveTaxa r := (Finset.mem_sdiff.mp (show z ∈ fiveTaxa r\q by rw [hz]; simp)).1
    have restore : q = (fiveTaxa r).erase z := by
      have twice := complement_twice (fiveTaxa r) q sub
      rw [hz,Finset.sdiff_singleton_eq_erase] at twice
      exact twice.symm
    have casesZ : z = r ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
      simpa only [fiveTaxa,range4,Finset.mem_insert,Finset.mem_singleton] using zmem
    rcases casesZ with rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [restore]
      simp [fiveTaxa,range4,r0,r1,r2,r3,Ne.symm r0,Ne.symm r1,Ne.symm r2,Ne.symm r3,
        fiveQuartets,Finset.ext_iff,iff_def,or_imp,forall_and]
    all_goals aesop
  · intro hq
    simp only [fiveQuartets,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Finset.mem_powersetCard.mpr
      constructor
      · simp [fiveTaxa,range4,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      · simp [r0,r1,r2,r3,Ne.symm r0,Ne.symm r1,Ne.symm r2,Ne.symm r3]

def collapseLast (r x : Nat) : Nat := if x = r then 4 else x

def expandLast (r x : Nat) : Nat := if x = 4 then r else x

theorem collapse_expand (r x : Nat) (hr : 4 ≤ r) (hx : x ∈ Finset.range 5) :
    collapseLast r (expandLast r x) = x := by
  have hlt : x < 5 := Finset.mem_range.mp hx
  by_cases h : x = 4
  · subst x; simp [expandLast,collapseLast]
  · have hxr : x ≠ r := by omega
    simp [expandLast,collapseLast,h,hxr]

theorem expand_collapse (r x : Nat) (hr : 4 ≤ r) (hx : x ∈ fiveTaxa r) :
    expandLast r (collapseLast r x) = x := by
  by_cases h : x = r
  · subst x; simp [expandLast,collapseLast]
  · have hx4 : x < 4 := by simpa [fiveTaxa,h] using hx
    have hne : x ≠ 4 := by omega
    simp [expandLast,collapseLast,h,hne]

theorem collapse_inj (r : Nat) (hr : 4 ≤ r) : Set.InjOn (collapseLast r) (fiveTaxa r) := by
  intro x hx y hy heq
  have eq := congrArg (expandLast r) heq
  simpa only [expand_collapse r x hr hx,expand_collapse r y hr hy] using eq

theorem collapse_image (r : Nat) (hr : 4 ≤ r) : (fiveTaxa r).image (collapseLast r) = Finset.range 5 := by
  have small (i : Nat) (hi : i ∈ Finset.range 4) : collapseLast r i = i := by
    have hlt := Finset.mem_range.mp hi
    have ne : i ≠ r := by omega
    simp [collapseLast,ne]
  have im : (Finset.range 4).image (collapseLast r) = Finset.range 4 := by
    calc
      _ = (Finset.range 4).image id := Finset.image_congr small
      _ = _ := by simp
  rw [fiveTaxa,Finset.image_insert,im]
  simpa [collapseLast] using (show insert 4 (Finset.range 4) = Finset.range 5 by decide +kernel)

end PendantKernel
