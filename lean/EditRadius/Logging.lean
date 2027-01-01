module

public import EditRadius.Index
public import EditRadius.Occurrence

@[expose] public noncomputable section

namespace EditRadius

open Finset

def witnessed {X T : Word} {n : ℕ} (t : Track X T n) (W : Word) (r : ℕ) (J : Finset Start) :
    Word → ℕ → List Slot → List ℕ → Prop
  | _, _, [], _ => True
  | L, i, s::ss, x::xs =>
    (freeAt J ss.length s →
      Carve t (L ++ sl W i x) s.value (inst W (x+s.width) ss xs) (motif W r s.address)) ∧
    witnessed t W r J (L ++ sl W i x ++ s.value) (x+s.width) ss xs
  | _, _, _, _ => False

/-- **Lemma 27** (`lem:clean`). The separated boxes give simultaneous comparisons on rows missing the free starts. -/
theorem slot_witnesses {W X L : Word} {r n i : ℕ} {J : Finset Start}
    {A K : Finset ℕ} {ss : List Slot} {xs : List ℕ} {z : List Event}
    (t : Track X (write 0 W z) n) (hn : n ≤ r)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (mem : ss ∈ listsOf (slotsOf W r K A) r) (hp : placed W r J i ss xs)
    (guard : guarded W X A r L i ss xs)
    (away : Disjoint (startKeys xs \ J) (hitsAt r z)) :
    witnessed t W r J L i ss xs := by
  induction ss generalizing L i xs with
  | nil => simp [witnessed]
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [placed] at hp
      rw [guarded] at guard
      rw [startKeys, (placed_lengths hp.2).1] at away
      obtain ⟨size, valid⟩ := listsOf_mem.mp mem
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp valid
      have tag : ss.length < r := size
      rw [witnessed]
      constructor
      · intro free
        have absent : (ss.length,x) ∉ hitsAt r z :=
          disjoint_left.mp away (mem_sdiff.mpr ⟨mem_insert_self .., free.2 x⟩)
        have width := (mem_slot.mp head).2.1
        exact guard.1 free.1 z n hz sz
          (hits_clear tag (Nat.add_le_add_left width x) absent) hn t
      · refine ih (listsOf_mem.mpr ⟨tag.le, tail⟩) hp.2 guard.2 (away.mono_left ?_)
        intro a ha
        obtain ⟨key, missing⟩ := mem_sdiff.mp ha
        exact mem_sdiff.mpr ⟨mem_insert_of_mem key, missing⟩

end EditRadius
