module

public import OutgroupRestriction.FrameDefs
public import OutgroupRestriction.Pin
public import OutgroupRestriction.General

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `lem:frame`. Keep the common crucial labels when padding a query.
The maximum-rank choice and the graph preservation are used in the readout. -/
theorem frame_pad {L : Type*} [DecidableEq L] (S C T : Finset L) (q : ℕ)
    (cs : C ⊆ S) (ts : T ⊆ S) (ns : 3 ≤ S.card) (nq : 3 ≤ q)
    (budget : C.card + T.card ≤ q) :
    ∃ U ⊆ S, C ⊆ U ∧ T ⊆ U ∧ 3 ≤ U.card ∧ U.card ≤ q := by
  have sub := union_subset cs ts
  obtain ⟨U,cu,us,h⟩ := exists_subsuperset_card_eq sub
    (le_min (show (C ∪ T).card ≤ q from (card_union_le C T).trans budget) (card_le_card sub))
    (min_le_right q S.card)
  exact ⟨U,us,union_subset_iff.mp cu |>.1,union_subset_iff.mp cu |>.2,
    by rw [h]; omega, by rw [h]; omega⟩

/-- `lem:sides`. Combine the marker budget, orbit alignment and pair data.
Mixed frames use one more query position. Rooted frames can read comparisons
from trinets in the exceptional case with all reticulations marked. -/
theorem frame_recovery {L : Type*} [DecidableEq L] (S : Finset L) (k q : ℕ)
    (rooted : Prop) (seen : Finset L → Prop) (result : Prop)
    (ns : 3 ≤ S.card) (level : 2 ≤ k) (budget : k + 1 ≤ q)
    (extra : k + 2 ≤ q ∨ rooted)
    (obs : ∀ U ⊆ S, 3 ≤ U.card → U.card ≤ q → seen U)
    (laws : FrameLaws S k rooted seen result) : result := by
  obtain ⟨C,cs,m,cm,A,b,a,o,coding,moves,rigid,copies,read,low,done⟩ := laws
  have samples (T : Finset L) (ts : T ⊆ S) (small : T.card ≤ m - 1 + 1) :
      ∃ f ∈ A.maps, ∀ x ∈ T, A.ok f x := by
    obtain ⟨U,us,cu,tu,three,size⟩ := frame_pad S C T q cs ts ns (by omega) (by omega)
    obtain ⟨f,hf,fit⟩ := (read U us cu three (obs U us three size)).1
    exact ⟨f,hf,fun x hx => fit x (tu hx)⟩
  have pairs (x : L) (xs : x ∈ S) (y : L) (ys : y ∈ S) : PairData A b a o x y := by
    by_cases pair : C.card + 2 ≤ q
    · have le : ({x,y} : Finset L).card ≤ 2 := card_le_two
      obtain ⟨U,us,cu,tu,three,size⟩ := frame_pad S C {x,y} q cs
        (insert_subset xs (singleton_subset_iff.mpr ys)) ns (by omega) (by omega)
      exact (read U us cu three (obs U us three size)).2 x (tu (by simp)) y (tu (by simp))
    exact low (extra.resolve_left (by omega)) (by omega) (by omega) x xs y ys
      (fun T ts n => obs T ts n.ge (by omega))
  apply done
  · exact align_sides S m A b a ⟨coding,moves,samples,rigid,copies⟩
      (fun x xs y ys => (pairs x xs y ys).2)
  exact fun x xs y ys => (pairs x xs y ys).1

/-- `thm:alllevels`. The rooted arity implication for simple pieces,
using low-rank trinets and the marked generator readout. -/
theorem rooted_arity {L V R : Type*} [DecidableEq L] (X : Finset L) (k : ℕ)
    (F G : Finset L → V) (cut : V → Finset L → Prop) (count : V → ℕ)
    (read : V → Finset L → R) (level : 2 ≤ k) (input : SimpleInput X k F G cut count read) :
    OrdinaryArity X k F G cut read := by
  intro S sx large a b fixed
  obtain ⟨nested,base,frames⟩ := input S sx large a b
  have obs := nested_agreement S (k + 1) (read (F S)) (read (G S)) nested
    (by rw [min_eq_left (by omega : k + 1 ≤ S.card)]; exact fixed)
  by_cases low : max (count (F S)) (count (G S)) ≤ 2
  · exact base low (fun T ts nt q => obs T ts nt (by omega))
  exact frame_recovery S k (k + 1) True _ _ (by omega) level le_rfl (.inr trivial)
    (fun U us nu q => obs U us (by omega) q) (frames (by omega) obs)

end OutgroupRestrictionProof
