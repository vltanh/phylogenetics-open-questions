module

public import GallCoverage.Padding
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {B : Type*} [DecidableEq B]

omit [DecidableEq B] in
lemma full_colors {K : ℕ} (E : Finset (Finset B)) (q : ℕ) (pos : 0 < q)
    (p : Finset B → Fin K) :
    (univ.filter (fun i => q ≤ (E.filter (fun a => p a = i)).card)).card ≤ E.card/q := by
  let C := univ.filter (fun i => q ≤ (E.filter (fun a => p a = i)).card)
  have h : ∑ _i ∈ C, q ≤ ∑ i ∈ C, (E.filter (fun a => p a = i)).card :=
    sum_le_sum fun _ hi => (mem_filter.mp hi).2
  rw [sum_card_fiberwise_eq_card_filter E C p,sum_const] at h
  exact (Nat.le_div_iff_mul_le pos).mpr (h.trans (card_filter_le ..))

lemma occupied_colors {K : ℕ} (M a : Finset B) (d : ℕ) (ha : a ∈ powersetCard d M)
    (p : Finset B → Fin K) :
    (a.biUnion (fun x => ((M.erase x).powersetCard (d-1)).image
      (fun b => p (insert x b)))).card ≤ d * (M.card-1).choose (d-1) := by
  refine card_biUnion_le.trans ?_
  rw [←(mem_powersetCard.mp ha).2]
  calc
    _ ≤ ∑ _x ∈ a, (M.card-1).choose (a.card-1) := by
      refine sum_le_sum fun x hx => card_image_le.trans ?_
      rw [card_powersetCard,card_erase_of_mem ((mem_powersetCard.mp ha).1 hx)]
    _ = _ := by rw [sum_const]; rfl

lemma choose_color {K : ℕ} (M a : Finset B) (E : Finset (Finset B)) (d q : ℕ)
    (pos : 0 < q)
    (budget : d * (M.card-1).choose (d-1) + M.card.choose d/q < K)
    (ha : a ∈ powersetCard d M) (sub : E ⊆ powersetCard d M)
    (p : Finset B → Fin K) :
    ∃ c : Fin K, (E.filter (fun b => p b = c)).card < q ∧
      ∀ b ∈ E, p b = c → Disjoint a b := by
  let occupied := a.biUnion (fun x => ((M.erase x).powersetCard (d-1)).image
    (fun b => p (insert x b)))
  let full := univ.filter (fun i => q ≤ (E.filter (fun b => p b = i)).card)
  have o : occupied.card ≤ _ := occupied_colors M a d ha p
  have f : full.card ≤ _ := full_colors E q pos p
  have n : E.card ≤ M.card.choose d := by rw [←card_powersetCard]; exact card_le_card sub
  have size : (occupied ∪ full).card < (univ : Finset (Fin K)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le ..).trans
      (Nat.add_le_add o (f.trans (Nat.div_le_div_right n)))) budget
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨c,lt_of_not_ge (fun h => hc (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))),?_⟩
  intro b hb h
  refine disjoint_left.mpr ?_
  intro x hx xb
  apply hc
  refine mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨b.erase x,?_,?_⟩⟩)
  · obtain ⟨sb,db⟩ := mem_powersetCard.mp (sub hb)
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ sb,by rw [card_erase_of_mem xb,db]⟩
  · rw [insert_erase xb,h]

/-- `lem:colour` -/
theorem capacity_coloring {B : Type*} [DecidableEq B]
    (M : Finset B) (d q K : ℕ) (pos : 0 < q)
    (budget : d * (M.card-1).choose (d-1) + M.card.choose d/q < K)
    (E : Finset (Finset B)) (sub : E ⊆ powersetCard d M) :
    ∃ p : Finset B → Fin K, (∀ i, (E.filter (fun a => p a = i)).card ≤ q) ∧
      ∀ a ∈ E, ∀ b ∈ E, a ≠ b → p a = p b → Disjoint a b := by
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,lt_of_le_of_lt (Nat.zero_le _) budget⟩,by simp⟩
  | @insert a E ha ih =>
    obtain ⟨ha',sub'⟩ := insert_subset_iff.mp sub
    obtain ⟨p,size,pair⟩ := ih sub'
    obtain ⟨c,hc,free⟩ := choose_color M a E d q pos budget ha' sub' p
    let f (u : Finset B) := if u = a then c else p u
    have f_on (u) (hu : u ∈ E) : f u = p u :=
      ite_eq_right (by rintro rfl; contradiction)
    have fc : f a = c := by simp [f]
    refine ⟨f,?_,?_⟩
    · intro i
      have eq : E.filter (fun b => f b = i) = E.filter (fun b => p b = i) :=
        filter_congr fun x hx => by rw [f_on x hx]
      rw [filter_insert,eq]
      split
      next e =>
        have : i = c := e.symm.trans fc
        rw [this]
        exact (card_insert_le ..).trans hc
      next => exact size i
    · intro u hu' v hv' ne he
      rcases mem_insert.mp hu' with rfl|hu <;> rcases mem_insert.mp hv' with rfl|hv
      · contradiction
      · rw [fc,f_on _ hv] at he
        exact free v hv he.symm
      · rw [fc,f_on _ hu] at he
        exact (free u hu he).symm
      · rw [f_on _ hu,f_on _ hv] at he
        exact pair _ hu _ hv ne he

end GallCoverageProof
