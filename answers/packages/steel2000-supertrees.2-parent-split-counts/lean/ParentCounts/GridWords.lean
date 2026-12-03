module
public import ParentCounts.Defs

@[expose] public section

namespace ParentCounts.GridWords

inductive Step (c : ℕ) where
  | left
  | right
  | diagonal (kind : Fin c)
  deriving DecidableEq

def advance {c : ℕ} : Step c → ℕ × ℕ
  | .left => (1,0)
  | .right => (0,1)
  | .diagonal _ => (1,1)

def position {c : ℕ} : List (Step c) → ℕ × ℕ
  | [] => (0,0)
  | step :: tail =>
      ((advance step).1 + (position tail).1, (advance step).2 + (position tail).2)

theorem position_append {c : ℕ} (a b : List (Step c)) :
    position (a ++ b) = ((position a).1 + (position b).1, (position a).2 + (position b).2) := by
  induction a with
  | nil => simp [position]
  | cons s a ih => simp [position, ih, Nat.add_assoc]

open Finset

def paths (c : ℕ) : ℕ → ℕ → Finset (List (Step c))
  | 0, 0 => {[]}
  | p+1, 0 => (paths c p 0).image (Step.left :: ·)
  | 0, q+1 => (paths c 0 q).image (Step.right :: ·)
  | p+1, q+1 => (paths c p (q+1)).image (Step.left :: ·) ∪
      ((paths c (p+1) q).image (Step.right :: ·) ∪
        (Finset.univ.product (paths c p q)).image (fun (k,w) => Step.diagonal k :: w))
termination_by p q => p+q

theorem mem_paths {c p q : ℕ} {w : List (Step c)} :
    w ∈ paths c p q ↔ position w = (p,q) := by
  induction w generalizing p q with
  | nil => cases p <;> cases q <;> simp [paths, position]
  | cons step w =>
    rename_i ih
    cases p <;> cases q <;> cases step <;>
      simp [paths, Finset.mem_image, position, advance, ih, Prod.ext_iff, Nat.one_add]

theorem card_paths (c p q : ℕ) : (paths c p q).card = delannoy c p q := by
  have cons_inj (s : Step c) : Function.Injective (s :: ·) := fun _ _ h => (List.cons.inj h).2
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => simp [paths, delannoy]
    | succ q ih =>
      rw [paths, Finset.card_image_of_injective _ (cons_inj Step.right), ih]
      simp [delannoy]
  | succ p ihp =>
    induction q with
    | zero =>
      rw [paths, Finset.card_image_of_injective _ (cons_inj Step.left), ihp]
      cases p <;> simp [delannoy]
    | succ q ihq =>
      let l := (paths c p (q+1)).image (Step.left :: ·)
      let r := (paths c (p+1) q).image (Step.right :: ·)
      let d := (Finset.univ.product (paths c p q)).image
        (fun (k,w) => Step.diagonal k :: w)
      have h₁ : Disjoint l (r ∪ d) := by
        rw [Finset.disjoint_left]
        intro w hl hr
        obtain ⟨tail, _, rfl⟩ := Finset.mem_image.mp hl
        rcases Finset.mem_union.mp hr with hr | hr
        · obtain ⟨_,_,he⟩ := Finset.mem_image.mp hr
          cases he
        · obtain ⟨⟨_,_⟩,_,he⟩ := Finset.mem_image.mp hr
          cases he
      have h₂ : Disjoint r d := by
        rw [Finset.disjoint_left]
        intro w hl hr
        obtain ⟨tail, _, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨⟨_,_⟩,_,he⟩ := Finset.mem_image.mp hr
        cases he
      have diagonalInject : Function.Injective (fun (p : Fin c × List (Step c)) => Step.diagonal p.1 :: p.2) := by
        rintro ⟨_,_⟩ ⟨_,_⟩ h
        simp_all
      rw [paths]
      change (l ∪ (r ∪ d)).card = _
      rw [Finset.card_union_of_disjoint h₁, Finset.card_union_of_disjoint h₂]
      dsimp [l,r,d]
      rw [Finset.card_image_of_injective _ (cons_inj Step.left),
        Finset.card_image_of_injective _ (cons_inj Step.right),
        Finset.card_image_of_injective _ diagonalInject,
        Finset.card_product, Finset.card_univ, Fintype.card_fin,
        ihp (q+1), ihq, ihp q, delannoy]
      omega

private theorem empty_of_position_zero {c : ℕ} {w : List (Step c)} (h : position w = (0,0)) :
    w = [] := by
  cases w with
  | nil => rfl
  | cons d ds =>
    cases d <;> simp [position, advance, Prod.ext_iff] at h

private theorem same_position_prefix {c : ℕ} {p q s t : List (Step c)}
    (pos : position p = position q) (word : p ++ s = q ++ t) : p = q ∧ s = t := by
  have vanish (p d : List (Step c)) (he : position p = position (p ++ d)) : d = [] := by
    rw [position_append] at he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    apply empty_of_position_zero
    apply Prod.ext <;> simp at h₁ h₂ ⊢ <;> omega
  rcases List.append_eq_append_iff.mp word with ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩
  · rw [vanish _ _ pos]
    simp
  · rw [vanish _ _ pos.symm]
    simp

def passes {c : ℕ} (i j : ℕ) (middle w : List (Step c)) : Prop :=
  ∃ pre post, position pre = (i,j) ∧ w = pre ++ middle ++ post

theorem passes_cons {c i j : ℕ} (d : Step c) (w middle : List (Step c)) :
    passes i j middle (d :: w) ↔
      (i = 0 ∧ j = 0 ∧ ∃ post, d :: w = middle ++ post) ∨
      ((advance d).1 ≤ i ∧ (advance d).2 ≤ j ∧
        passes (i - (advance d).1) (j - (advance d).2) middle w) := by
  constructor
  · rintro ⟨pre, post, hpos, he⟩
    cases pre with
    | nil =>
      have hi := (congrArg Prod.fst hpos).symm
      have hj := (congrArg Prod.snd hpos).symm
      exact Or.inl ⟨hi, hj, post, he⟩
    | cons e earlier =>
      have he' : d = e ∧ w = earlier ++ middle ++ post := List.cons.inj he
      obtain ⟨rfl, hw⟩ := he'
      have hi := congrArg Prod.fst hpos
      have hj := congrArg Prod.snd hpos
      change (advance d).1 + (position earlier).1 = i at hi
      change (advance d).2 + (position earlier).2 = j at hj
      exact Or.inr ⟨by omega, by omega, earlier, post, Prod.ext (by dsimp; omega)
        (by dsimp; omega), hw⟩
  · rintro (⟨rfl, rfl, post, he⟩ | ⟨hi, hj, pre, post, hpos, he⟩)
    · exact ⟨[], post, rfl, he⟩
    · refine ⟨d :: pre, post, ?_, congrArg (d :: ·) he⟩
      simp only [position, hpos, Prod.ext_iff, Prod.fst, Prod.snd]
      omega

open scoped Classical in
theorem card_passes (c p q i j : ℕ) (middle : List (Step c))
    (hi : i + (position middle).1 ≤ p) (hj : j + (position middle).2 ≤ q) :
    ((paths c p q).filter (passes i j middle)).card =
      delannoy c i j * delannoy c (p - i - (position middle).1) (q - j - (position middle).2) := by
  let left := paths c i j
  let right := paths c (p - i - (position middle).1) (q - j - (position middle).2)
  let join := fun pair : List (Step c) × List (Step c) => pair.1 ++ middle ++ pair.2
  have enum : (paths c p q).filter (passes i j middle) = (left.product right).image join := by
    ext w
    simp only [Finset.mem_filter, mem_paths, Finset.mem_image]
    constructor
    · rintro ⟨hpos, pre, post, hpre, rfl⟩
      refine ⟨(pre,post), Finset.mem_product.mpr ⟨mem_paths.mpr hpre, mem_paths.mpr ?_⟩, rfl⟩
      rw [position_append, position_append, hpre] at hpos
      have h₁ := congrArg Prod.fst hpos
      have h₂ := congrArg Prod.snd hpos
      apply Prod.ext <;> simp at h₁ h₂ ⊢ <;> omega
    · rintro ⟨⟨pre,post⟩, hmem, rfl⟩
      obtain ⟨hpre,hpost⟩ := Finset.mem_product.mp hmem
      have pos₁ := mem_paths.mp hpre
      have pos₂ := mem_paths.mp hpost
      refine ⟨?_, pre, post, pos₁, rfl⟩
      dsimp [join]
      rw [position_append, position_append, pos₁, pos₂]
      apply Prod.ext <;> simp <;> omega
  have inject : Set.InjOn join (left.product right) := by
    rintro ⟨pre,post⟩ hm ⟨pre',post'⟩ hm' he
    have hl := mem_paths.mp (Finset.mem_product.mp hm).1
    have hr := mem_paths.mp (Finset.mem_product.mp hm').1
    simp only [join, List.append_assoc] at he
    obtain ⟨hle, hre⟩ := same_position_prefix (hl.trans hr.symm) he
    exact Prod.ext hle (List.append_inj_right hre rfl)
  rw [enum, Finset.card_image_of_injOn inject]
  exact (Finset.card_product left right).trans
    (by simp only [left, right, card_paths])

end ParentCounts.GridWords
