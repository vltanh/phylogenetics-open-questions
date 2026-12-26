module
public import QuartetPack.Ranks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetPack
open Finset
open scoped Classical

variable {X I : Type*} {H : Set (Set X)}

theorem exclude (h : Nested H) (a b c d : X) (p : Edge H a b c d) :
    ¬ Edge H a c b d := by
  rintro q
  rcases p with ⟨S, hs, u, v, w, z⟩ | ⟨S, hs, u, v, w, z⟩ <;>
    rcases q with ⟨T, ht, i, j, k, l⟩ | ⟨T, ht, i, j, k, l⟩
  · exact (h S hs T ht a u i).elim (fun e => k (e v)) (fun e => w (e j))
  · exact (h S hs T ht b v i).elim (fun e => k (e u)) (fun e => z (e j))
  · exact (h S hs T ht c u j).elim (fun e => l (e v)) (fun e => w (e i))
  · exact (h S hs T ht d v j).elim (fun e => l (e u)) (fun e => z (e i))

theorem saturate (a b c d x : X) (p : Edge H a b c d) :
    Edge H a b c x ∨ Edge H a x c d := by
  rcases p with ⟨S, hs, u, v, w, z⟩ | ⟨S, hs, u, v, w, z⟩ <;> by_cases e : x ∈ S
  · exact Or.inr (Or.inl ⟨S, hs, u, e, w, z⟩)
  · exact Or.inl (Or.inl ⟨S, hs, u, v, w, e⟩)
  · exact Or.inl (Or.inr ⟨S, hs, u, e, w, z⟩)
  · exact Or.inr (Or.inr ⟨S, hs, u, v, w, e⟩)

theorem conflict (h : Nested H) (a b c d x : X) :
    ¬(Edge H a b c d ∧ (Edge H a c b x ∨ Edge H a x b c) ∧
      (Edge H a c x d ∨ Edge H a d x c)) := by
  have reverseLast (i j k l : X) (p : Edge H i j k l) : Edge H i j l k := by
    rcases p with ⟨S, hs, u, v, w, z⟩ | ⟨S, hs, u, v, w, z⟩
    · exact Or.inl ⟨S, hs, u, v, z, w⟩
    · exact Or.inr ⟨S, hs, v, u, w, z⟩
  rintro ⟨p, q, r⟩
  rcases saturate _ _ _ _ x p with l | l
  · exact q.elim (exclude h _ _ _ _ l) (exclude h _ _ _ _ (reverseLast _ _ _ _ l))
  · exact r.elim (exclude h _ _ _ _ l) (exclude h _ _ _ _ (reverseLast _ _ _ _ l))

theorem unitShift (a b c : Prop) (e : ¬(a ∧ b ∧ c)) :
    bit (¬a) + bit (¬b) + bit (¬c) = 1 + thresholds a b c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp_all [bit, thresholds]

theorem packed {hit : I → Prop} {s : Finset I} {k v : ℕ} (p : Pack hit s k v) :
    loss s hit = k + v := by
  induction p with
  | rest => simp
  | @step s k v i j l ij il jl hi hj hl bad _ ih =>
    unfold loss at *
    rw [sum_insert (by simp [ij, il, hi]), sum_insert (by simp [jl, hj]), sum_insert hl]
    have p := unitShift _ _ _ bad
    omega

theorem optimum {hit : X → I → Prop} {s : Finset I} {k : ℕ} {v : X → ℕ}
    (p : ∀ x, Pack (hit x) s k (v x)) (x : X) :
    (∀ y, loss s (hit x) ≤ loss s (hit y)) ↔ (∀ y, v x ≤ v y) := by
  simp only [fun y => packed (p y), Nat.add_le_add_iff_left]

theorem certificate {hit : X → I → Prop} {s : Finset I} {k : ℕ} {v : X → ℕ}
    (p : ∀ x, Pack (hit x) s k (v x)) (x : X) (e : loss s (hit x) = k) :
    ∀ y, loss s (hit x) ≤ loss s (hit y) := by
  intro y
  rw [e, packed (p y)]
  omega

theorem native (s : Finset I) (hit : I → Prop) :
    loss s hit + (∑ i ∈ s, bit (hit i)) = s.card := by
  unfold loss
  rw [← sum_add_distrib]
  have h (i : I) : bit (¬hit i) + bit (hit i) = 1 := by
    by_cases e : hit i <;> simp [e, bit]
  simp [h]

end QuartetPack
