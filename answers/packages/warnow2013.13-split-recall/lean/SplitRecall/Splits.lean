module

public import SplitRecall.Descend

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Relation
open Vertex

variable {r p h : ℕ} {u v w a b c : Vertex r p h} {bits : Fin r → Bool}


private theorem address_card (h : ℕ) : Fintype.card (Address h) + 1 = 2*2^h := by
  simp only [Address,Fintype.card_sigma,Fintype.card_fin]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc,pow_succ]; omega

private def kinds : Vertex r p h ≃
    (Fin (p+2*r+2) ⊕ Fin (p+4) ⊕ ((Bool × Fin r) × Address h)) where
  toFun
    | .spine i => .inl i
    | .tip a => .inr (.inl a)
    | .marker s z => .inr (.inr (s,z))
  invFun
    | .inl i => .spine i
    | .inr (.inl a) => .tip a
    | .inr (.inr (s,z)) => .marker s z
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with _|(_|⟨s,z⟩) <;> rfl

theorem full_card (bits : Fin r → Bool) (p h : ℕ) :
    (fullSplits (p := p) (h := h) bits).card = splitBudget r p h := by
  have sub : univ.image (namedVertex (p := p) (h := h) bits) ⊆ univ.erase root := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_erase.mpr ⟨named_ne_root _ _,mem_univ _⟩
  have inj : Function.Injective (fun v : Vertex r p h => (descendants bits v)ᶜ) :=
    fun _ _ e => descendants_inj bits (compl_injective e)
  rw [split_image,card_image_of_injective _ inj,internal,card_sdiff_of_subset sub,
    card_image_of_injective _ (named_injective bits),card_erase_of_mem (mem_univ _),
    card_univ,card_univ,Fintype.card_congr kinds]
  simp only [Leaf,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    splitBudget]
  have z := congrArg (fun x => 2*r*x) (address_card h)
  simp only [mul_add,mul_one] at z
  rw [← mul_assoc] at z
  rw [show 2*r*2*2^h=2*r*2^h+2*r*2^h by ring] at z
  omega

theorem position_mono (k : Path u v) : position u ≤ position v := by
  induction k with
  | refl => exact le_rfl
  | @tail x y _ e ih =>
    apply ih.trans
    cases x <;> cases y <;> simp [position,parentChild] at * <;> grind

theorem spine_path (j : Fin (p+2*r+2)) (v : Vertex r p h) :
    Path (.spine j) v ↔ j.val ≤ position v := by
  constructor
  · exact fun k => position_mono k
  have k := from_root v
  induction k with
  | refl =>
    intro hj
    have e : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst j; exact .refl
  | @tail x y _ e ih =>
    intro hy
    by_cases l : j.val ≤ position x
    · exact (ih l).tail e
    have g : y = .spine j := by
      cases x <;> cases y <;> simp [position,parentChild] at * <;> grind
    subst y; exact .refl

theorem central_mem (bits : Fin r → Bool) (h : ℕ) (i : Fin (p+1)) :
    centralSplit (h := h) bits i ∈ fullSplits bits := by
  let j : Fin (p+2*r+2) := ⟨r + i.val + 1,by omega⟩
  rw [split_image]
  refine mem_image.mpr ⟨.spine j,in_internal.mpr ⟨?_,?_⟩,?_⟩
  · intro e
    have a := congrArg position e
    simp [root,position,j] at a
  · rintro (x|⟨⟨s,a⟩,z⟩) <;> simp [namedVertex]
  ext x
  rw [mem_compl,descendant_mem,spine_path]
  rcases x with x|⟨⟨s,a⟩,z⟩
  · simp [centralSplit,namedVertex,position,attachment,j]
    split_ifs <;> omega
  cases s <;> cases eq : bits a <;> simp [centralSplit,namedVertex,position,slotIndex,eq,j] <;> omega

theorem central_inj (bits : Fin r → Bool) (p h : ℕ) :
    Function.Injective (centralSplit (p := p) (h := h) bits) := by
  have le (i j : Fin (p+1)) (e : centralSplit (h := h) bits i = centralSplit bits j) :
      i.val ≤ j.val := by
    let x : Leaf r p h := .inl ⟨i.val+1,by omega⟩
    have hx : x ∈ centralSplit bits i := by simp [x,centralSplit]
    rw [e] at hx
    simpa [x,centralSplit] using hx
  intro i j e
  exact Fin.ext (le_antisymm (le i j e) (le j i e.symm))

theorem central_disjoint {x y : Fin r → Bool} (p h : ℕ) (ne : x ≠ y) :
    Disjoint (centralSplits (p := p) (h := h) x) (centralSplits y) := by
  refine disjoint_left.mpr ?_
  intro S hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,e⟩ := mem_image.mp hy
  apply ne
  ext a
  let z : Leaf r p h := .inr ((x a,a),⟨0,by positivity⟩)
  have k : z ∈ centralSplit x i := by simp [z,centralSplit]
  rw [← e] at k
  simpa [z,centralSplit] using k

end SplitRecall

namespace SplitRecallResult

open SplitRecall Finset

theorem central_split_family (r p h : ℕ) (_hr : 0 < r) :
    (∀ bits : Fin r → Bool,
      centralSplits (p := p) (h := h) bits ⊆ fullSplits (p := p) (h := h) bits ∧
      (centralSplits (p := p) (h := h) bits).card = p + 1 ∧
      (fullSplits (p := p) (h := h) bits).card = splitBudget r p h) ∧
    (∀ x y : Fin r → Bool, x ≠ y →
      Disjoint (centralSplits (p := p) (h := h) x) (centralSplits (p := p) (h := h) y)) := by
  refine ⟨fun bits => ⟨?_,?_,full_card bits p h⟩,fun _ _ => central_disjoint p h⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact central_mem bits h i
  rw [centralSplits,card_image_of_injective _ (central_inj bits p h),card_univ,Fintype.card_fin]

end SplitRecallResult
