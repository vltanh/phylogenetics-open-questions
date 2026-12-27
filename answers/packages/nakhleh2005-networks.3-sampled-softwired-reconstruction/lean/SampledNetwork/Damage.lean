module

public import SampledNetwork.Bayes

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

namespace Damage

variable {m b g : ℕ} {P : Type} [DecidableEq P]

def valid (allowed : Finset P → Prop) (b : ℕ) (x y : Fin m → Finset P) :=
  changeCount x y ≤ b ∧ ∀ i, x i = y i ∨ allowed (y i)

lemma middle {allowed : Finset P → Prop} {x y : Fin m → Finset P}
    (hx : ∀ i, allowed (x i)) (hy : ∀ i, allowed (y i))
    (small : changeCount x y ≤ 2 * b) :
    ∃ z, valid allowed b x z ∧ valid allowed b y z := by
  let S := univ.filter fun i => x i ≠ y i
  change S.card ≤ 2 * b at small
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq (min_le_right b S.card)
  let z := fun i => if i ∈ U then y i else x i
  have hz (i) : allowed (z i) := by unfold z; split; exact hy _; exact hx _
  refine ⟨z,⟨?_,fun i => Or.inr (hz i)⟩,⟨?_,fun i => Or.inr (hz i)⟩⟩
  · suffices changeCount x z ≤ U.card by omega
    apply card_le_card
    intro i hi
    by_contra n
    exact (mem_filter.mp hi).2 (by simp [z,n])
  suffices changeCount y z ≤ (S \ U).card by rw [card_sdiff_of_subset sub] at this; omega
  apply card_le_card
  intro i hi
  have ne := (mem_filter.mp hi).2
  have outside : i ∉ U := fun h => ne (by simp [z,h])
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun eq => ne (by simp [z,outside,eq])⟩,outside⟩

lemma adversary [Fintype P] (allowed : Finset P → Prop) (b : ℕ)
    (loss : (Fin m → Finset P) → ℝ) :
    ∃ A : (Fin m → Finset P) → Fin m → Finset P,
      (∀ x, valid allowed b x (A x)) ∧ (∀ x y, valid allowed b x y → loss y ≤ loss (A x)) := by
  have h (x : Fin m → Finset P) :
      ∃ z, valid allowed b x z ∧ ∀ y, valid allowed b x y → loss y ≤ loss z := by
    let s := univ.filter (valid allowed b x)
    have hx : x ∈ s := mem_filter.mpr ⟨mem_univ _,⟨by simp [changeCount],fun _ => Or.inl rfl⟩⟩
    obtain ⟨z,hz,q⟩ := exists_max_image s loss ⟨x,hx⟩
    exact ⟨z,(mem_filter.mp hz).2,fun y hy => q _ (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩
  choose A ha best using h
  exact ⟨A,ha,best⟩

abbrev Word (g : ℕ) := Fin g → Bool

def flip (j : Fin g) (r : Word g) : Word g := Function.update r j (!r j)

lemma swap_twice (j : Fin g) : Function.Involutive (flip j) := by
  intro r
  simp [flip]

lemma distinct (j : Fin g) (r : Word g) : r ≠ flip j r := by
  intro h
  have := congrFun h j
  cases he : r j <;> simp [flip,he] at this

def scarce (b : ℕ) (a : Flags m g) :=
  ∃ j, (univ.filter (fun i => a i j = true)).card ≤ 2*b

lemma close (j : Fin g) (r : Word g) (a : Flags m g)
    (send : (Fin g → Option Bool) → Finset P)
    (small : (univ.filter (fun i => a i j = true)).card ≤ 2*b) :
    changeCount (fun i => send (reveal r a i)) (fun i => send (reveal (flip j r) a i)) ≤
      2*b := by
  refine le_trans (card_le_card ?_) small
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra n
  apply (mem_filter.mp hi).2
  refine congrArg send ?_
  funext k
  by_cases hk : k = j
  · subst k
    simp [reveal,n]
  simp [reveal,flip,hk]

end Damage

end

end SampledNetwork
