module

public import CoopMinimumFaces.Packing

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Filling

variable {m i j p a b c d lo hi s t : ℤ} {k l n : ℕ} {S R : Support}
  {D : Table} {h : ℤ → ℕ}


variable {e : Bool} {f : ℤ → Bool}

theorem direct (H : Cap m S D h) (rep : ∀ z, 0 ≤ z → z ≤ m → f z = (band i j z ^^ e))
    (empty : ¬∃ a b, Chosen S h a b ∧ i ≤ a ∧ b ≤ j) : TwoBands m S h f := by
  let u := fun z => band i (min j m) z ^^ e
  let v := fun _ : ℤ => false
  have eq : ∀ z, 0 ≤ z → z ≤ m → f z = u z := by
    intro z hz zm
    simp [u, rep z hz zm, band, le_min_iff, zm]
  refine ⟨u,v,⟨i,min j m,e,fun _ _ _ => rfl⟩,⟨1,0,false,?_⟩,?_,?_⟩
  · intro z _ _
    simp [v,band,show ¬(1 ≤ z ∧ z ≤ 0) by omega]
  · intro z hz zm
    simp [eq z hz zm, v]
  intro a b E
  obtain ⟨au,ab,bm,_⟩ := H.support E
  unfold spread switch
  rw [eq a au (by omega), eq b (by omega) bm]
  by_cases q : Chosen S h a b
  · have h := fun x y => empty ⟨a,b,q,x,y⟩
    by_cases ia : i ≤ a
    · have bj : ¬ b ≤ j := fun bj => h ia bj
      simp [q, u, v, band, le_min_iff, bj, show ¬m+1 ≤ m by omega]
    simp [q,u,v,band,ia]
  simp [q,v]

theorem separate (H : Cap m S D h) (rep : ∀ z, 0 ≤ z → z ≤ m → f z = (band i j z ^^ e))
    (cd : Chosen S h c d) (ic : i ≤ c) (dj : d ≤ j) : TwoBands m S h f := by
  obtain ⟨_,cl,dm,_⟩ := H.support cd.1
  let u := fun z => band i (m+1) z ^^ e
  let v := band (j+1) m
  refine ⟨u,v,⟨i,m+1,e,fun _ _ _ => rfl⟩,⟨j+1,m,false,?_⟩,?_,?_⟩
  · intro z _ _
    simp [v]
  · intro z hz zm
    rw [rep z hz zm]
    by_cases zj : z ≤ j
    · simp [u,v,band,zj, show z ≤ m+1 by omega, show ¬j+1 ≤ z by omega]
    simp [u,v,band,zj, show z ≤ m+1 by omega, show j+1 ≤ z by omega,
      show i ≤ z by omega, zm]
  intro a b E
  obtain ⟨au,ab,bm,_⟩ := H.support E
  have no : a < i → b ≤ j := by
    intro ai
    by_contra! jb
    exact H.exposed cd E (by omega) (by omega)
  unfold spread switch
  rw [rep a au (by omega),rep b (by omega) bm]
  have base := show i ≤ m+1 by omega
  have am := show a ≤ m by omega
  have am' := show a ≤ m+1 by omega
  have bm' := show b ≤ m+1 by omega
  by_cases q : Chosen S h a b
  · have cb := H.overlap q cd
    have ad := H.overlap cd q
    have aj : a ≤ j := by omega
    have ib : i ≤ b := by omega
    simp [q,u,v,band,aj,ib,am',bm',bm,base,show ¬j+1 ≤ a by omega]
    by_cases ia : i ≤ a
    · simp [ia,show b < j+1 ↔ b ≤ j by omega]
    simp [ia,no (by omega),show ¬j+1 ≤ b by have := no (by omega); omega]
  · simp [q,u,v,band,am',bm',am,bm]
    by_cases ia : i ≤ a
    · simp [ia,show i ≤ b by omega, show j+1 ≤ a ↔ ¬a ≤ j by omega,
        show j+1 ≤ b ↔ ¬b ≤ j by omega]
      split <;> split <;> omega
    have bj := no (by omega)
    simp [ia,bj,show ¬j+1 ≤ a by omega,show ¬j+1 ≤ b by omega]

theorem Cap.two_bands (H : Cap m S D h) (color : BandColor m f) : TwoBands m S h f := by
  obtain ⟨i,j,e,rep⟩ := color
  by_cases ex : ∃ a b, Chosen S h a b ∧ i ≤ a ∧ b ≤ j
  · obtain ⟨a,b,ab,ia,bj⟩ := ex
    exact separate H rep ab ia bj
  exact direct H rep ex

end Filling

end
end CoopMinimumFaces
