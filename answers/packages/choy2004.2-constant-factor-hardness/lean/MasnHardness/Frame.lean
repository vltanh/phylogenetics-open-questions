module

public import MasnHardness.Binary
public import MasnHardness.Switching

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

namespace LiteralCase
open Arm

variable {q : ℕ} {W : Switch q} {i j k : Slot q} {r s : Layer q}
  {x y z : Arm q} {A B H : Finset (Slot q)} {S : Finset (Arm q)}
  {K : Finset (Option (Slot q))}

lemma later (i : Slot q) (b : Bool) : whenAt (tap i b) < whenAt (backbone i) := by
  unfold backbone
  split
  next h => simp only [whenAt,adv_eq h]; omega
  next h => simp only [whenAt];omega

lemma forward (h : y ∈ straight x) : whenAt x < whenAt y := by
  cases x with
  | split i =>
    rw [straight,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [whenAt]
  | fork i b =>
    rw [straight,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> simp [whenAt]
  | tap i b =>
    cases b
    · rw [straight,frame,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact later _ _
      · simp only [whenAt];omega
    · obtain rfl := mem_singleton.mp h
      exact later _ _
  | _ => contradiction

lemma base_closed (m : leanArm A y) (h : x ∈ incomingBase y) : leanArm A x := by
  cases y with
  | split i =>
    by_cases k : i = 0
    · simp [k,incomingBase] at h
    · rw [incomingBase,ite_eq_right k,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> trivial
  | fork | tip => obtain rfl := mem_singleton.mp h;trivial
  | tap | done =>
    rw [incomingBase,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> trivial
  | _ => contradiction

lemma base_in (m : leanArm A x) (h : x ≠ split 0) :
    1 ≤ (incomingBase x).card ∧ (incomingBase x).card ≤ 2 := by
  cases x with
  | split i =>
    have e : i ≠ 0 := fun e => h (congrArg split e)
    simp [incomingBase,e]
  | tap | done | fork | tip => simp [incomingBase]
  | _ => contradiction

lemma base_counts (m : leanArm A x) :
    ((∃ a, sign x = some a) ∧ (active (leanArm A) straight x).card = 0) ∨
    ((incomingBase x).card = 2 ∧ (active (leanArm A) straight x).card = 1) ∨
    (active (leanArm A) straight x).card = 2 := by
  cases x with
  | split i | fork i b =>
    right;right
    simp [active,straight,filter_insert,filter_singleton,leanArm]
  | tap i b =>
    have k : leanArm A (backbone i) := by unfold backbone;split <;> trivial
    have ne : backbone i ≠ tip i := by unfold backbone;split <;> simp
    cases b
    · by_cases t : leanArm A (tip i) <;> simp [incomingBase,active,straight,frame,filter_insert,filter_singleton,k,t,ne]
    · simp [incomingBase,active,straight,filter_singleton,k]
  | done | tip => exact Or.inl ⟨⟨_,rfl⟩,rfl⟩
  | _ => contradiction

lemma sign_unique {a : Option (Slot q)} (m : sign x = some a) (n : sign y = some a) : x = y := by
  cases x <;> simp [sign] at m <;> subst a <;> cases y <;> simp [sign] at n
  · rfl
  · rw [n]

def plain (A : Finset (Slot q)) : Blueprint (Arm q) (Option (Slot q)) where
  use := leanArm A
  up := incomingBase
  dn := straight
  rank := whenAt
  mark := fun x => if leanArm A x then sign x else none
  root := split 0
  eq := fun _ _ => base_edges
  closed := fun _ _ => base_closed
  lower := fun _ _ => forward
  rootUsed := trivial
  rootIn := by simp [incomingBase]
  inDegree := fun _ => base_in
  outDegree := by intro x m; have := base_counts m; omega
  sink := by
    intro x
    by_cases k : leanArm A x
    · rw [ite_eq_left k,and_iff_right k]
      constructor
      · rintro ⟨a,g⟩
        cases x <;> first | contradiction | rfl
      · intro g
        rcases base_counts k with h|h|h
        · exact h.1
        · omega
        · omega
    · simp [k]
  distinct := by
    intro x y a h k
    split at h <;> split at k <;> first | contradiction | exact sign_unique h k
  reduced := by intro x m h k;have := base_counts m;omega

def frameNet (A : Finset (Slot q)) := (plain A).graph

lemma framed : x ∈ (frameNet A).vertices ↔ leanArm A x :=
  show x ∈ verticesOf (leanArm A) ↔ _ from by simp [verticesOf]

lemma frame_edge : Edge (frameNet A) x y ↔ leanArm A y ∧ y ∈ straight x := arrows_iff

lemma frame_tags {a : Option (Slot q)} :
    (frameNet A).label x = some a ↔ leanArm A x ∧ sign x = some a := by
  change (if leanArm A x then sign x else none) = some a ↔ _
  split <;> simp_all only [true_and,false_and,reduceCtorEq]

def chosen (A : Finset (Slot q)) : Finset (Option (Slot q)) := insert none (A.image some)

lemma chosen_mem : some i ∈ chosen A ↔ i ∈ A := by simp [chosen]

lemma chosen_end (A : Finset (Slot q)) : none ∈ chosen A := mem_insert_self _ _

lemma chosen_size (A : Finset (Slot q)) : (chosen A).card = A.card + 1 := by
  rw [chosen,card_insert_of_notMem (by simp),card_image_of_injective]
  exact fun _ _ e => Option.some.inj e

lemma framed_labels (A : Finset (Slot q)) : Labels (frameNet A) = chosen A := by
  ext a
  rw [labels_iff]
  cases a with
  | none => exact iff_of_true ⟨.done,frame_tags.mpr ⟨trivial,rfl⟩⟩ (chosen_end _)
  | some i =>
    rw [chosen_mem]
    constructor
    · rintro ⟨x,g⟩
      obtain ⟨m,e⟩ := frame_tags.mp g
      have k : x = tip i := sign_unique e rfl
      subst x
      exact m
    · intro e
      exact ⟨tip i,frame_tags.mpr ⟨e,rfl⟩⟩

lemma full_frame : Labels (frameNet (univ : Finset (Slot q))) = univ := by
  rw [framed_labels]
  ext a
  cases a <;> simp [chosen]

def pack : Arm q → Option (Slot q × Fin 6)
  | .split i => some (i,0)
  | .fork i false => some (i,1)
  | .fork i true => some (i,2)
  | .tap i false => some (i,3)
  | .tap i true => some (i,4)
  | .tip i => some (i,5)
  | _ => none

def unpack : Option (Slot q × Fin 6) → Arm q
  | none => done
  | some (i,b) =>
    if b = 0 then split i else if b = 1 then fork i false else if b = 2 then fork i true
    else if b = 3 then tap i false else if b = 4 then tap i true else tip i

lemma unpacked (h : leanArm A x) : unpack (pack x) = x := by
  cases x with
  | fork i b | tap i b => cases b <;> rfl
  | _ => first | rfl | contradiction

lemma frame_size (A : Finset (Slot q)) :
    (frameNet A).vertices.card ≤ depth q := by
  have inj : Set.InjOn pack ((frameNet A).vertices : Set (Arm q)) := by
    intro x hx y hy e
    exact (unpacked (framed.mp hx)).symm.trans ((congrArg unpack e).trans (unpacked (framed.mp hy)))
  rw [← card_image_iff.mpr inj]
  exact (card_le_univ _).trans (by simp [depth,Slot,mul_comm])

end LiteralCase

end
end MasnHardnessChallenge
