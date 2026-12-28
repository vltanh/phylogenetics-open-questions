module

public import MasnHardness.Parcel

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M F : Finset (Triple q)} {e f : Triple q}
  {a : Token q t} {i : Slot q} {c : Axis}

def guards (q t : ℕ) : Finset (Token q t) := insert .cap (univ.image Token.guard)

lemma guard_inj (q t : ℕ) : Function.Injective (Token.guard (q:=q) (t:=t)) :=
  fun _ _ e => Token.guard.inj e

lemma guard_card (q t : ℕ) : (guards q t).card = t+2 := by
  rw [guards,card_insert_of_notMem (by simp),card_image_of_injective _ (guard_inj q t)]
  simp [Slot]

lemma spare_size (q t : ℕ) : (univ \ guards q t).card = 11*(q+1) := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,guard_card,token_size]
  omega

lemma guard_iff : a ∈ guards q t ↔ a = .cap ∨ ∃ i, a = .guard i := by
  simp [guards,eq_comm]

lemma receipt_clear {h : DegreeThree M} : receipt h e c ∉ guards q t := by
  simp [receipt,guard_iff]

lemma pair_clear {b : Bool} : Token.localPair i b ∉ guards q t := by simp [guard_iff]

def steps (n : ℕ) := List.finRange (n+1)

def tailForm (q t i : ℕ) : Form (Token q t) :=
  comb (((steps t).drop i).map fun x => .leaf (.guard x)) (.leaf .cap)

lemma steps_mem {n : ℕ} (i : Slot n) : i ∈ steps n := List.mem_finRange i

lemma steps_drop {n : ℕ} (i : Slot n) :
    (steps n).drop i.val = i :: (steps n).drop (i.val+1) := by
  rw [List.drop_eq_getElem_cons (by simp [steps];omega)]
  simp [steps]

lemma steps_end (n : ℕ) : (steps n).drop (n+1) = [] :=
  List.drop_eq_nil_of_le (by simp [steps])

lemma tail_eq (i : Slot t) :
    tailForm q t i.val = .fork (.leaf (.guard i)) (tailForm q t (i.val+1)) := by
  unfold tailForm
  rw [steps_drop,List.map_cons,comb]

lemma tail_end : tailForm q t (t+1) = .leaf .cap := by
  rw [tailForm,steps_end]
  rfl

lemma tail_sound (q t : ℕ) : (tailForm q t 0).sound := by
  have h := (List.nodup_finRange (t+1)).map (guard_inj q t)
  have d : Disjoint (collected ((steps t).map fun x => Form.leaf (Token.guard x)))
      (Form.leaf (Token.cap (q:=q) (t:=t))).tags := by
    simp [disjoint_left,collect_mem,Form.tags]
    grind
  have g := tidy.leaves h
  rw [List.map_map] at g
  exact g.prepend (t:=Form.leaf (Token.cap (q:=q) (t:=t))) trivial d

lemma tail_tags (q t : ℕ) : (tailForm q t 0).tags = guards q t := by
  ext a
  rw [tailForm,comb_tags,mem_union,collect_mem,guard_iff]
  simp [Form.tags,steps_mem,or_comm]

lemma clear_guard (x : Token q t) (h : x ∈ guards q t) :
    x = .cap ∨ ∃ i, x = .guard i := guard_iff.mp h

end
end MasnHardnessChallenge
