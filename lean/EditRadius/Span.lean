module

public import EditRadius.Slices
public import EditRadius.Scripts

@[expose] public noncomputable section

namespace EditRadius

open Finset

def part (W : Word) (i j : ℕ) (s : List Event) := write i (sl W i j) s

theorem legal_iff {i j : ℕ} {A : Finset ℕ} {s : List Event} :
    legal j A i s ↔ (∀ a ∈ s, eventOK j A i a) ∧ s.Pairwise (fun a b => advance a ≤ b.pos) := by
  induction s generalizing i with
  | nil => simp [legal]
  | cons a s ih =>
    rw [legal, ih, List.forall_mem_cons, List.pairwise_cons]
    constructor
    · rintro ⟨ha, hs, hp⟩
      have hi : i ≤ advance a := ha.1.trans (Nat.le_add_right _ _)
      exact ⟨⟨ha, fun b hb => ⟨hi.trans (hs b hb).1, (hs b hb).2⟩⟩,
        fun b hb => (hs b hb).1, hp⟩
    · rintro ⟨⟨ha, hs⟩, he, hp⟩
      exact ⟨ha, fun b hb => ⟨he b hb, (hs b hb).2⟩, hp⟩

theorem legal_split {i j : ℕ} {A : Finset ℕ} {s t : List Event} :
    legal j A i (s++t) ↔ legal j A i s ∧ legal j A i t ∧
      ∀ a ∈ s, ∀ b ∈ t, advance a ≤ b.pos := by
  simp only [legal_iff, List.forall_mem_append, List.pairwise_append]
  tauto

theorem legal_restrict {i j a b : ℕ} {A : Finset ℕ} {s : List Event} (h : legal j A i s)
    (bounds : ∀ e ∈ s, a ≤ e.pos ∧ advance e ≤ b) : legal b A a s := by
  obtain ⟨hs, hp⟩ := legal_iff.mp h
  exact legal_iff.mpr ⟨fun e he => ⟨(bounds e he).1, (bounds e he).2, (hs e he).2.2⟩, hp⟩

theorem legal_join {i j k : ℕ} {A : Finset ℕ} {s t : List Event} (hi : i ≤ j) (hj : j ≤ k)
    (hs : legal j A i s) (ht : legal k A j t) : legal k A i (s++t) := by
  have left := (legal_iff.mp hs).1
  have right := (legal_iff.mp ht).1
  refine legal_split.mpr ⟨legal_restrict hs ?_, legal_restrict ht ?_, ?_⟩
  · exact fun e he => ⟨(left e he).1, (left e he).2.1.trans hj⟩
  · exact fun e he => ⟨hi.trans (right e he).1, (right e he).2.1⟩
  · exact fun a ha b hb => (left a ha).2.1.trans (right b hb).1

theorem part_path {W : Word} {i j : ℕ} {A : Finset ℕ} {s : List Event}
    (hi : i ≤ j) (hj : j ≤ W.length) (hs : legal j A i s) :
    Path s.length (sl W i j) (part W i j s) := by
  refine (legal_sound (sl W i j) i A s ?_).1
  rwa [sl_length hj, Nat.add_sub_of_le hi]

theorem part_cons {W : Word} {i j : ℕ} {A : Finset ℕ} {a : Event} {s : List Event}
    (hj : j ≤ W.length) (h : legal j A i (a::s)) :
    part W i j (a::s) = sl W i a.pos ++ a.emit.toList ++ part W (advance a) j s := by
  rw [legal] at h
  have hi := h.1.1
  have he := h.1.2.1
  have ha : a.pos ≤ advance a := Nat.le_add_right _ _
  have prefix_eq : (sl W i j).take (a.pos-i) = sl W i a.pos := by
    rw [← sl_join W hi (ha.trans he)]
    exact List.take_left' (sl_length (ha.trans (he.trans hj)))
  have suffix_eq : (sl W i j).drop (advance a-i) = sl W (advance a) j := by
    rw [← sl_join W (hi.trans ha) he]
    exact List.drop_left' (sl_length (he.trans hj))
  unfold part
  rw [write, prefix_eq, suffix_eq]

theorem part_join {W : Word} {i j k : ℕ} {A : Finset ℕ} {s t : List Event}
    (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ W.length)
    (hs : legal j A i s) (ht : legal k A j t) :
    part W i k (s++t) = part W i j s ++ part W j k t := by
  induction s generalizing i with
  | nil =>
    change part W i k t = sl W i j ++ part W j k t
    cases t with
    | nil => exact (sl_join W hi hj).symm
    | cons a t =>
      have h := legal_join hi hj hs ht
      rw [List.nil_append] at h
      have ha := (legal_iff.mp ht).1 a List.mem_cons_self
      rw [part_cons hk h, part_cons hk ht, ← List.append_assoc, ← List.append_assoc,
        sl_join W hi ha.1]
  | cons a s ih =>
    have h := legal_join hi hj hs ht
    rw [List.cons_append] at h ⊢
    rw [part_cons hk h, part_cons (hj.trans hk) hs]
    rw [legal] at hs
    rw [ih hs.1.2.1 hs.2, ← List.append_assoc]

end EditRadius
