module

public import EditRadius.Stitch
public import EditRadius.Logging

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 27** (`lem:clean`). Assembly of the local comparisons and the unchanged parts. -/
theorem assemble {q n r i : ℕ} {U A : Fin q → Word} {J : Finset Start}
    {W X T L : Word} {ss : List Slot} {xs : List ℕ} (t : Track X T n)
    (d : Descriptors W r J ss U A) (hp : placed W r J i ss xs)
    (h : X = L ++ inst W i ss xs) (pieces : witnessed t W r J L i ss xs) :
    ∃ b : Fin q → ℕ, ∀ c : Fin q → ℕ, (∀ k : Fin q, k.val < ss.length → c k = b k) →
      SplitAt U A c (initial q ss.length) (inst W i ss xs) (T.drop (t.f L.length))
        (draw W r J (extendCounts c) i ss xs) (n-t.u L.length) := by
  induction ss generalizing L i xs with
  | nil =>
    refine ⟨fun _ => 0, ?_⟩
    intro c _
    have path := reverse_budget (t.right L.length (by simp [h]))
    have rest : X.drop L.length = inst W i [] xs := by rw [h, List.drop_left]
    rw [rest] at path
    simpa [initial, inst, draw] using SplitAt.fixed (U := U) (A := A) (c := c) path
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [placed] at hp
      rw [witnessed] at pieces
      obtain ⟨hq, hu, ha, tail⟩ := d.step
      have split : X = L ++ sl W i x ++ s.value ++ inst W (x+s.width) ss xs := by
        simpa [inst] using h
      obtain ⟨v, piece⟩ := one_piece (s := s) t split hu ha pieces.1
      obtain ⟨e, suffix⟩ := ih tail hp.2 split pieces.2
      refine ⟨fun k => if k.val = ss.length then v else e k, ?_⟩
      intro c hc
      have head : c ⟨ss.length,hq⟩ = v := by
        simpa using hc ⟨ss.length,hq⟩ (Nat.lt_succ_self _)
      have agree : ∀ k : Fin q, k.val < ss.length → c k = e k := by
        intro k hk
        simpa only [ite_eq_right hk.ne] using hc k (Nat.lt_succ_of_lt hk)
      rw [List.length_cons, inst, draw, at_slot c hq, head]
      exact stitch hq t split (piece c head) (suffix c agree)

end EditRadius
