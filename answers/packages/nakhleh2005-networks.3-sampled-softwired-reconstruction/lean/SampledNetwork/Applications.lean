module

public import SampledNetwork.Records
public import SampledNetwork.Degrees
public import SampledNetwork.Decode

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {Ω : Type} [Fintype Ω] {m : ℕ} {w : Fin m → Ω → ℝ} {β : ℝ}


lemma mass_mono {w : Ω → ℝ} {A B : Ω → Prop} (nonneg : ∀ x, 0 ≤ w x)
    (le : ∀ x, A x → B x) : eventMass w A ≤ eventMass w B :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_filter.mpr ⟨mem_univ _,le _ (mem_filter.mp h).2⟩) fun x _ _ => nonneg x

lemma mass_all {w : Ω → ℝ} {A : Ω → Prop} (total : (∑ x, w x) = 1) (all : ∀ x, A x) :
    eventMass w A = 1 := by simp [eventMass,all,total]

lemma retention {P : Type} {R T : Fin m → Ω → Finset P} {p : P} {α : ℝ}
    (positive : 0 < α) (law : retain w T R α)
    (mass : ∀ i, β ≤ eventMass (w i) (fun x => p ∈ T i x)) :
    ∀ i, α * β ≤ eventMass (w i) (fun x => p ∈ R i x) :=
  fun i => (mul_le_mul_of_nonneg_left (mass i) positive.le).trans (law.2 p i)

lemma both_bounds {P : Type} [Fintype P] [DecidableEq P]
    (rate : 0 < β)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (lower upper : Finset P) (R : Fin m → Ω → Finset P)
    (sound : ∀ i x, R i x ⊆ upper)
    (frequent : ∀ p ∈ lower, ∀ i, β ≤ eventMass (w i) (fun x => p ∈ R i x))
    (bad : Finset P → Prop) (ok : ∀ Q, lower ⊆ Q → Q ⊆ upper → ¬bad Q)
    (B : ℕ) (bound : lower.card ≤ B) :
    productMass w (fun a => bad (recovered 0 (fun i => R i (a i)))) ≤
      B * Real.exp (-(m : ℝ) * β) ∧
    ∀ (b : ℕ) (D : (Fin m → Ω) → Fin m → Finset P),
      (∀ a, changeCount (fun i => R i (a i)) (D a) ≤ b) → 2 * (b : ℝ) < m * β →
      productMass w (fun a => bad (recovered b (D a))) ≤ B * risk m β b := by
  have witness : ∀ p ∈ lower, ∃ z ∈ lower, ∀ i x, z ∈ R i x → p ∈ R i x :=
    fun p h => ⟨p,h,fun _ _ => id⟩
  have scale (z : ℝ) : lower.card * Real.exp z ≤ B * Real.exp z :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (Real.exp_pos _).le
  constructor
  · exact le_trans (protocol nonneg lower upper lower (fun p i x => p ∈ R i x) R sound witness
      (fun a i => R i (a i)) (fun _ => unchanged _) bad ok (fun p h =>
        clean_tail _ nonneg total (frequent p h))) (scale _)
  intro b D change margin
  exact le_trans (protocol nonneg lower upper lower (fun p i x => p ∈ R i x) R sound witness
    D change bad ok (fun p h => tilted_tail _ rate nonneg total (frequent p h) margin))
    (scale _)

namespace Network

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  {N : Network V X} {sw : Fin m → Ω → V → V} {k : ℕ}

lemma binary.required_count (h : N.binary) (level : N.levelAtMost k) :
    N.required.card ≤ (2 + 3*k) * (Fintype.card X - 1) := by
  have sub : N.required.card ≤ N.arcs.card := card_image_le
  have scale := h.retic_bound level
  have c := h.total_degrees.2.1
  rw [add_mul,mul_assoc]
  omega

omit [DecidableEq V] in
lemma sound_pair {s : V → V} (hs : N.legalSwitch s) : N.pairs s ⊆ N.possible := by
  rintro ⟨C,D⟩ m
  exact mem_possible.mpr ⟨s,hs,mem_product.mp m⟩

omit [Fintype X] [DecidableEq X] in
lemma configuration (h : N.binary) (law : N.marginal w sw β)
    (total : ∀ i, (∑ x, w i x) = 1) (upper : β ≤ 1)
    (u : V) {s : V → V} (hs : N.legalSwitch s) (i : Fin m) :
    β ≤ eventMass (w i) (fun x => ∀ y ∈ N.block u, N.retic y → s y = sw i x y) := by
  by_cases big : 1 < (N.block u).card
  · exact law _ (N.block_in u) big s hs i
  refine le_trans upper (mass_all (w := w i) (total i) ?_).ge
  intro _ y hy r
  have b := h.hybrid_block r
  rw [block_eq hy] at b
  exact (big b).elim

lemma binary.frequent_pair (h : N.binary) (law : N.marginal w sw β)
    (legal : ∀ i x, N.legalSwitch (sw i x)) (upper : β ≤ 1)
    (nonneg : ∀ i x, 0 ≤ w i x) (total : ∀ i, (∑ x, w i x) = 1)
    (p : Duo X) (mp : p ∈ N.required) (i : Fin m) :
    β ≤ eventMass (w i) (fun x => p ∈ N.pairs (sw i x)) := by
  rcases p with ⟨C,D⟩
  obtain ⟨u,v,a,rfl,rfl⟩ := mem_required.mp mp
  obtain ⟨s,hs,e⟩ := h.joint a
  exact le_trans (configuration h law total upper u hs i)
    (mass_mono (nonneg i) (fun x agree => mem_product.mpr (e _ (legal i x) agree)))

lemma binaryTreeChild.soft_bound (h : N.binaryTreeChild) (level : N.levelAtMost k) :
    N.softwired.card ≤ (4 * Fintype.card X - 3) * 2 ^ k := by
  let T (v : V) := (univ.filter N.legalSwitch).image fun s => N.desc s univ v
  have sub : N.softwired ⊆ univ.biUnion T := by
    intro C m
    obtain ⟨s,hs,b⟩ := (mem_filter.mp m).2
    obtain ⟨_,_,u,rfl⟩ := project_iff.mp b
    exact mem_biUnion.mpr ⟨u,mem_univ _,mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩⟩
  refine le_trans (card_le_card sub) (le_trans card_biUnion_le ?_)
  calc
    _ ≤ ∑ _ : V, 2^k := by
      refine sum_le_sum fun u _ => le_trans (encode_bound (fun s => N.desc s univ u)
        ((N.block u).filter N.retic) (fun _ m => (mem_filter.mp m).2) ?_)
        (Nat.pow_le_pow_right (by decide) (level _ (N.block_in _)))
      exact fun _ _ hs ht same => h.core.desc_eq hs ht
        (fun x hx r => same x (mem_filter.mpr ⟨hx,r⟩))
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by
        have := h.retics_small
        have := h.core.total_degrees.1
        omega)

end Network

end

end SampledNetwork
