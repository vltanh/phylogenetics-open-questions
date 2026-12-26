module
public import SparseSplits.Sunlet
public import SparseSplits.Cut
public import SparseSplits.Interior
public import SparseSplits.Needed
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

theorem rigidity {n : ℕ} (hn : 6 ≤ n) (D : Finset ℕ → Prop) (ring : (ℕ → ℕ) → Prop)
    (model : profile n D ring) (allCuts : ∀ S ∈ certificate n, D S) :
    ∃ p, Layout n p ∧ ring p ∧ correct n p := by
  rcases model with ⟨B,hB,agree⟩|⟨p,hp,ringP,spec⟩
  · obtain ⟨_,_,sep,link⟩ := certificateFacts n hn
    obtain ⟨S,hS,h⟩ := incompatible _ link sep B hB
    exact (agree S (allCuts S hS) h).elim
  · exact ⟨p,hp,ringP,(sunlet hn).2 p hp fun S hS =>
      spec S (allCuts S hS) (substantial hn S hS)⟩

theorem design {n : ℕ} (hn : 6 ≤ n) (b : ℕ) :
    ∃ F : Fin ((n-2)*(2*b+1)) → Finset ℕ,
      (∀ j, interior n (F j) ∧ stepCut n id (F j)) ∧
      ∀ (D : Finset ℕ → Prop) (ring : (ℕ → ℕ) → Prop), profile n D ring →
        (univ.filter fun j => ¬ D (F j)).card ≤ 2*b →
        ∃ p, Layout n p ∧ ring p ∧ correct n p := by
  have e : Fintype.card (↥(certificate n) × Fin (2*b+1)) = (n-2)*(2*b+1) := by
    simp [(certificateFacts n hn).1]
  let a := Fintype.equivFinOfCardEq e
  let F (j : Fin ((n-2)*(2*b+1))) := (a.symm j).1.val
  refine ⟨F,fun j => ⟨substantial hn _ (a.symm j).1.property,
    (sunlet hn).1 _ (a.symm j).1.property⟩,?_⟩
  intro D ring model few
  apply rigidity hn D ring model
  intro S hs
  by_contra bad
  let f (i : Fin (2*b+1)) := a (⟨S,hs⟩,i)
  have size : (univ.image f).card = 2*b+1 := by
    have inj : Function.Injective f := fun i j eq => congrArg Prod.snd (a.injective eq)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have sub : univ.image f ⊆ univ.filter fun j => ¬D (F j) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    simpa [F,f] using bad
  have := (card_le_card sub).trans few
  omega

theorem lower {n m b : ℕ} (hn : 6 ≤ n) (F : Fin m → Finset ℕ)
    (h : ∀ j, interior n (F j) → stepCut n id (F j))
    (hr : ∀ p, Layout n p → ¬ correct n p →
      2*b < (univ.filter fun j => interior n (F j) ∧ ¬ stepCut n p (F j)).card) :
    (n-2) * (2*b+1) ≤ m := by
  let G := fun j => if interior n (F j) then F j else ({0,1} : Finset ℕ)
  apply needed (b := b) hn G
  · intro j
    unfold G
    split
    · exact h _ ‹_›
    · exact (sunlet hn).1 _ (mem_union_left _ (by simp [anchors]))
  · intro p hp wrong
    refine (hr p hp wrong).trans_le (card_le_card ?_)
    intro j hj
    obtain ⟨u,t,f⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨u,by simpa [G,t] using f⟩

end SparseSplits
