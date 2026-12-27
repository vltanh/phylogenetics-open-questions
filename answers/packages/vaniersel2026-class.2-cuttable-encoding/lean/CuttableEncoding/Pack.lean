module

public import CuttableEncoding.Mix

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Tableau

variable {d k : ℕ}

noncomputable def bits (k : ℕ) : Letter k ≃ List.Vector Bool k :=
  Fintype.equivOfCardEq (by simp)

noncomputable def chunk (x : Stream k) (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => (bits k (x i)).toList ++ chunk x (i+1) n

lemma chunk_len (x : Stream k) (i n : ℕ) : (chunk x i n).length = n*k := by
  induction n generalizing i with
  | zero => simp [chunk]
  | succ n ih => simp [chunk,ih,Nat.succ_mul,add_comm]

lemma chunk_join (x : Stream k) (i n m : ℕ) :
    chunk x i (n+m) = chunk x i n ++ chunk x (i+n) m := by
  induction n generalizing i with
  | zero => simp [chunk]
  | succ n ih =>
    rw [Nat.succ_add,chunk,chunk,ih]
    rw [Nat.add_right_comm i 1 n,List.append_assoc,Nat.add_assoc]

lemma chunk_eq (x y : Stream k) (i n : ℕ) :
    chunk x i n = chunk y i n ↔ ∀ j, i ≤ j → j < i+n → x j = y j := by
  induction n generalizing i with
  | zero => simp [chunk]; omega
  | succ n ih =>
    constructor
    · intro e
      rw [chunk,chunk] at e
      obtain ⟨h0,h1⟩ := List.append_inj e (by simp)
      intro j hj hj'
      by_cases e : j = i
      · subst j
        exact (bits k).injective (List.Vector.toList_injective h0)
      exact (ih _).mp h1 j (by omega) (by omega)
    intro h
    rw [chunk,chunk,h i le_rfl (by omega)]
    exact congrArg (_ ++ ·) ((ih _).mpr (fun j hj hj' => h j (by omega) (by omega)))

noncomputable def pack (x : Word d k) : List Bool := chunk (extend x) 0 d

lemma pack_len (x : Word d k) : (pack x).length = d*k := chunk_len _ _ _

lemma pack_inj {x y : Word d k} (h : pack x = pack y) : x = y := by
  funext i
  simpa [read_extend] using (chunk_eq _ _ _ _).mp h i (Nat.zero_le _) (by omega)

lemma drop_chunk {x y : Word d k} {t : ℕ} (ht : t ≤ d)
    (h : ∀ i : Fin d, t ≤ i.val → x i = y i) :
    (pack x).drop (t*k) = (pack y).drop (t*k) := by
  have eq (z : Word d k) :
      (pack z).drop (t*k) = chunk (extend z) t (d-t) := by
    have e := chunk_join (extend z) 0 t (d-t)
    rw [Nat.add_sub_of_le ht,Nat.zero_add] at e
    unfold pack
    rw [e,← chunk_len (extend z) 0 t,List.drop_left]
  rw [eq,eq,chunk_eq]
  intro i hi hi'
  have e := h ⟨i,by omega⟩ hi
  simpa [extend,show i < d by omega] using e

lemma drop_reverse {x y : Word d k} {t : ℕ} (ht : t ≤ d)
    (h : ∀ i : Fin d, i.val < t → x i = y i) :
    (pack x).reverse.drop ((d-t)*k) = (pack y).reverse.drop ((d-t)*k) := by
  have eq (z : Word d k) :
      (pack z).reverse.drop ((d-t)*k) = (chunk (extend z) 0 t).reverse := by
    have e := chunk_join (extend z) 0 t (d-t)
    rw [Nat.add_sub_of_le ht,Nat.zero_add] at e
    unfold pack
    rw [e,List.reverse_append]
    have len : ((chunk (extend z) t (d-t)).reverse).length = (d-t)*k := by
      simp [chunk_len]
    rw [←len,List.drop_left]
  rw [eq,eq,List.reverse_inj,chunk_eq]
  intro i _ hi
  have e := h ⟨i,by omega⟩ (show i < t by omega)
  simpa [extend,show i < d by omega] using e

end Tableau

namespace Switch

abbrev Hub := Bool × Bool

abbrev Address (h : ℕ) := Hub × List.Vector Bool (h+3)

def Close {h : ℕ} (x y : Address h) (n : ℕ) :=
  x.1 = y.1 ∧ x.2.toList.drop n = y.2.toList.drop n

def Shortcut {h : ℕ} (s : ℕ) (f : Address h ≃ Address h) :=
  ∀ x y : Address h, ∃ (u v : Address h) (i j r : ℕ),
    Close x u i ∧ Close y v j ∧ Close (f u) (f v) r ∧ i+j+r+(s+1) < h+4

end Switch

end CuttableEncodingProof
