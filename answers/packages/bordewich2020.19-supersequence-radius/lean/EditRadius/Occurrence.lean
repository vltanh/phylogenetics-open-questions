module

public import EditRadius.Placement
public import EditRadius.Carve

@[expose] public noncomputable section

namespace EditRadius

open Finset

def guarded (W X : Word) (A : Finset ℕ) (r : ℕ) :
    Word → ℕ → List Slot → List ℕ → Prop
  | _, _, [], _ => True
  | L, i, s::ss, x::xs =>
    (s.mobile = true → ∀ (z : List Event) (n : ℕ),
      legal W.length A 0 z → z.length ≤ 2*r → clearBox r x (x+s.width) z → n ≤ r →
      ∀ t : Track X (write 0 W z) n,
        Carve t (L ++ sl W i x) s.value (inst W (x+s.width) ss xs) (motif W r s.address)) ∧
    guarded W X A r (L ++ sl W i x ++ s.value) (x+s.width) ss xs
  | _, _, _, _ => False

def describes (W X : Word) (A K : Finset ℕ) (r : ℕ) (l : List Event)
    (i : ℕ) (s : List Event) (ss : List Slot) (xs : List ℕ) :=
  ss.length ≤ s.length ∧ (∀ a ∈ ss, a ∈ slotsOf W r K A) ∧
    placed W r ∅ i ss xs ∧ inst W i ss xs = part W i W.length s ∧
      guarded W X A r (part W 0 i l) i ss xs

theorem inst_earlier {W : Word} {r i j : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) (le : j ≤ i) :
    inst W j ss xs = sl W j i ++ inst W i ss xs := by
  cases ss with
  | nil =>
    have hi := (placed_lengths h).2
    simpa only [inst,sl,List.take_length] using (sl_join W le hi).symm
  | cons s ss =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [placed] at h
      rw [inst,inst,←List.append_assoc,←List.append_assoc,sl_join W le h.1.1]

theorem describe_earlier {W X : Word} {A K : Finset ℕ} {r i j : ℕ}
    {l s : List Event} {ss : List Slot} {xs : List ℕ}
    (h : describes W X A K r l i s ss xs) (le : j ≤ i)
    (hl : legal j A 0 l) (hs : legal W.length A i s) :
    describes W X A K r l j s ss xs := by
  obtain ⟨size,labels,hp,eq,all⟩ := h
  have hw := (placed_lengths hp).2
  refine ⟨size,labels,placed_earlier hp le,?_,?_⟩
  · rw [inst_earlier hp le,eq,part_earlier le hw le_rfl hs]
  · cases ss with
    | nil => simp [guarded]
    | cons a ss =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        rw [placed] at hp
        rw [guarded,part_more (Nat.zero_le _) le hw hl, List.append_assoc _ (sl W j i) _,
          sl_join W le hp.1.1] at all
        exact all

end EditRadius
