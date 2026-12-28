module
public import WernQuartets.Rules
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Cherry
open Finset
open scoped Classical

lemma second_flip {α : Type} {R : Rule α} (co : Coherent R) {a b c d : α}
    (h : Apart a b c d) (p : R a b c d) : R a b d c := by
  exact co.swap (by grind only [Apart]) (co.flip (by grind only [Apart]) (co.swap h p))

private lemma excludes {α : Type} {R : Rule α} (co : Coherent R) {a b c d : α}
    (h : Apart a b c d) (p : R a b c d) : ¬ R a d c b := by
  intro q
  exact co.thin (by grind only [Apart]) (second_flip co h p)
    (second_flip co (by grind only [Apart]) q)

private lemma two_rays {α : Type} {R : Rule α} (co : Coherent R) {a b c d r : α}
    (h : Apart a b c d) (k : r ≠ a) (l : r ≠ b) (m : r ≠ c) (n : r ≠ d)
    (p : R a b r c) (q : R a b r d) : R a b c d := by
  have pc := second_flip co (by grind only [Apart]) p
  have qd := second_flip co (by grind only [Apart]) q
  rcases co.sat (x := d) (by grind only [Apart]) (by grind only [Apart])
      (by grind only [Apart]) (by grind only [Apart]) n.symm pc with yes|ad
  · exact yes
  rcases co.sat (x := c) (by grind only [Apart]) (by grind only [Apart])
      (by grind only [Apart]) (by grind only [Apart]) m.symm qd with yes|ac
  · exact second_flip co (by grind only [Apart]) yes
  · exact (co.thin (by grind only [Apart]) ad ac).elim

lemma exists_pair {α : Type} [Fintype α] (h : 3 ≤ Fintype.card α) {R : Rule α}
    (co : Coherent R) : ∃ a b, a ≠ b ∧ ∀ c d, Apart a b c d → R a b c d := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card α by simpa)
  let r := f 2
  let P := (univ : Finset (α × α)).filter fun p => p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r
  let A (a b : α) := univ.filter fun z => Apart a b r z ∧ R a b r z
  have mem {a b z : α} : z ∈ A a b ↔ Apart a b r z ∧ R a b r z := by simp [A]
  have np : P.Nonempty :=
    ⟨(f 0,f 1),mem_filter.mpr ⟨mem_univ _,f.injective.ne (by decide : (0 : Fin 3) ≠ 1),
      f.injective.ne (by decide : (0 : Fin 3) ≠ 2),f.injective.ne (by decide : (1 : Fin 3) ≠ 2)⟩⟩
  obtain ⟨⟨a,b⟩,ab,maximal⟩ := exists_max_image P (fun p => (A p.1 p.2).card) np
  have ⟨an,ar,br⟩ : a ≠ b ∧ a ≠ r ∧ b ≠ r := (mem_filter.mp ab).2
  have better (u v x : α) (ap : Apart u v r x) (alt : R u x r v) :
      (A u v).card < (A u x).card := by
    have no := excludes co (by grind only [Apart]) alt
    have extra : v ∈ A u x := mem.mpr ⟨by grind only [Apart],alt⟩
    apply card_lt_card
    refine ⟨?_,fun rev => ?_⟩
    · intro y hy
      obtain ⟨ay,p⟩ := mem.mp hy
      have xy : x ≠ y := by rintro rfl; exact no p
      exact mem.mpr ⟨by grind only [Apart],(co.sat ay (by grind only [Apart])
        (by grind only [Apart]) (by grind only [Apart]) xy p).resolve_left no⟩
    · have av := (mem.mp (rev extra)).1
      exact av.2.2.2.2.1 rfl
  have bound (u v : α) (hu : u ≠ v) (ur : u ≠ r) (vr : v ≠ r) :
      (A u v).card ≤ (A a b).card :=
    maximal (u,v) (mem_filter.mpr ⟨mem_univ _,hu,ur,vr⟩)
  have all (x : α) (ap : Apart a b r x) : R a b r x := by
    rcases co.total ap with p|p|p
    · exact p
    · have alt : R b x r a := second_flip co (by grind only [Apart])
        (co.swap (by grind only [Apart]) p)
      have size : A a b ⊆ A b a := fun z hz =>
        mem.mpr ⟨by have := (mem.mp hz).1; grind only [Apart],co.flip (mem.mp hz).1 (mem.mp hz).2⟩
      exact (not_lt_of_ge (bound b x (by grind only [Apart]) br (by grind only [Apart]))
        ((card_le_card size).trans_lt (better b a x (by grind only [Apart]) alt))).elim
    · exact (not_lt_of_ge (bound a x (by grind only [Apart]) ar (by grind only [Apart]))
        (better a b x ap (second_flip co (by grind only [Apart]) p))).elim
  refine ⟨a,b,an,?_⟩
  intro c d hcd
  by_cases rc : r = c
  · subst c
    exact all d hcd
  by_cases rd : r = d
  · subst d
    exact second_flip co (by grind only [Apart]) (all c (by grind only [Apart]))
  exact two_rays co hcd ar.symm br.symm rc rd (all c (by grind only [Apart]))
    (all d (by grind only [Apart]))

lemma subtype_coherent {α : Type} {R : Rule α} (co : Coherent R) (P : α → Prop) :
    Coherent (fun a b c d : Subtype P => R a b c d) := by
  have nz {a b : Subtype P} (ne : a ≠ b) : (a : α) ≠ b := fun h => ne (Subtype.ext h)
  have apart {a b c d : Subtype P} (h : Apart a b c d) : Apart (a : α) b c d :=
    ⟨nz h.1,nz h.2.1,nz h.2.2.1,nz h.2.2.2.1,nz h.2.2.2.2.1,nz h.2.2.2.2.2⟩
  exact ⟨fun h => co.flip (apart h),fun h => co.swap (apart h),fun h => co.thin (apart h),
    fun h => co.total (apart h),fun h i j k l => co.sat (apart h) (nz i) (nz j) (nz k) (nz l)⟩

end WernQuartets.Cherry
