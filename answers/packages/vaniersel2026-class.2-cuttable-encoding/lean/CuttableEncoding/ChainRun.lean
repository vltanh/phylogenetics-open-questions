module

public import CuttableEncoding.Wheel

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace ChainFamily

open scoped Fin.CommRing

variable {V A : Type} {s m : ℕ} {G : Graph V} {c : Fin (m+3) ↪ V}

structure Data (A : Type) (s : ℕ) (G : Graph V) where
  port : A → Fin (s+2) → V
  leaf : A → Fin (s+2) → V
  prev : A → Fin (s+2) → V
  next : A → Fin (s+2) → V
  port_inj : ∀ a, Function.Injective (port a)
  port_leaf : ∀ a i, port a i ≠ leaf a i
  prev_succ : ∀ a (t : ℕ) (ht : t+1 < s+2), prev a ⟨t+1,ht⟩ = port a ⟨t,by omega⟩
  next_succ : ∀ a (t : ℕ) (ht : t+1 < s+2), next a ⟨t,by omega⟩ = port a ⟨t+1,ht⟩
  port_adj : ∀ a i v, G.Adj (port a i) v ↔ v = leaf a i ∨ v = prev a i ∨ v = next a i
  leaf_adj : ∀ a i v, G.Adj (leaf a i) v ↔ v = port a i

variable (D : Data A s G)

def Meets (G : Graph V) (D : Data A s G) :=
  ∀ {m : ℕ} {c : Fin (m+3) ↪ V}, Cycle G.Adj c → ∃ a t i, c i = D.port a t

lemma rotate_eq (i : Fin (m+3)) (j : ℕ) :
    CycleAt (m := m) (i.val + j) = i + (j : Fin (m+3)) := by
  change ((↑(i.val+j) : Fin (m+3))) = _
  rw [Nat.cast_add,Fin.cast_val_eq_self]

lemma cycle_next (h : Cycle G.Adj c) (i : Fin (m+3)) :
    G.Adj (c i) (c (i+1)) := by
  have e := h i
  rw [rotate_eq,Nat.cast_one] at e
  exact e

lemma cycle_prev (h : Cycle G.Adj c) (i : Fin (m+3)) :
    G.Adj (c i) (c (i-1)) := by
  have e := cycle_next h (i-1)
  rw [sub_add_cancel] at e
  exact G.symmetric e

lemma cycle_ne (i : Fin (m+3)) : c (i-1) ≠ c (i+1) := by
  intro e
  have h := c.injective e
  have k : (1 : Fin (m+3)) + 1 = 0 := by
    apply add_left_cancel (a := i)
    rw [← add_assoc,← h,sub_add_cancel,add_zero]
  have hv := congrArg Fin.val k
  simp only [Fin.add_def, Fin.val_one,Fin.val_zero,Nat.mod_eq_of_lt (show 1+1<m+3 by omega)] at hv
  omega

lemma cycle_not_leaf (h : Cycle G.Adj c) (i : Fin (m+3)) (a : A)
    (t : Fin (s+2)) : c i ≠ D.leaf a t := by
  intro e
  have p := cycle_prev h i
  have n := cycle_next h i
  rw [e,D.leaf_adj] at p n
  exact cycle_ne i (p.trans n.symm)

lemma port_neighbors (h : Cycle G.Adj c) {a : A} {t : Fin (s+2)}
    {i : Fin (m+3)} (e : c i = D.port a t) :
    (c (i-1) = D.prev a t ∧ c (i+1) = D.next a t) ∨
      (c (i+1) = D.prev a t ∧ c (i-1) = D.next a t) := by
  have p := cycle_prev h i
  have n := cycle_next h i
  rw [e,D.port_adj] at p n
  have hp := cycle_not_leaf D h (i-1) a t
  have hn := cycle_not_leaf D h (i+1) a t
  have he := cycle_ne (c := c) i
  grind

lemma first_port (hit : Meets G D) (h : Cycle G.Adj c) :
    ∃ a i, c i = D.port a 0 := by
  obtain ⟨a,⟨t,ht⟩,i,e⟩ := hit h
  use a
  induction t generalizing i with
  | zero => exact ⟨i,e⟩
  | succ t ih =>
    have hprev : ∃ j, c j = D.prev a ⟨t+1,ht⟩ := by
      rcases port_neighbors D h e with hs|hs <;> exact ⟨_,hs.1⟩
    obtain ⟨j,hj⟩ := hprev
    have hj' : c j = D.port a ⟨t,by omega⟩ := by simpa [D.prev_succ] using hj
    exact ih (by omega) j hj'

lemma chain_sequence (a : A) (f : ℕ → Fin (m+3)) (h : Cycle G.Adj c)
    (zero : c (f 0) = D.port a 0) (one : c (f 1) = D.port a 1)
    (adj : ∀ n, G.Adj (c (f (n+1))) (c (f (n+2))))
    (ne : ∀ n, c (f n) ≠ c (f (n+2))) :
    ∀ n, ∀ hn : n < s+2, c (f n) = D.port a ⟨n,hn⟩ := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact fun _ => zero
  | one =>
    intro hn
    simpa [Fin.ext_iff] using one
  | more n ih ih' =>
    intro hn
    have h0 := ih (by omega)
    have h1 := ih' (by omega)
    have h2 := adj n
    rw [h1,D.port_adj] at h2
    rcases h2 with e|e|e
    · exact (cycle_not_leaf D h _ _ _ e).elim
    · have he : c (f (n+2)) = D.port a ⟨n,by omega⟩ := by simpa [D.prev_succ] using e
      exact (ne n (h0.trans he.symm)).elim
    simpa [D.next_succ _ _ hn] using e

lemma port_bridge (a : A) (i : Fin (s+2)) :
    Bridge G.Adj (D.port a i) (D.leaf a i) := by
  refine ⟨(D.port_adj _ _ _).mpr (Or.inl rfl),?_⟩
  rintro ⟨w,head,last,path⟩
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp last
  cases p with
  | nil => simp [(D.port_leaf _ _).symm] at head
  | cons x xs =>
    obtain ⟨y,hy⟩ : ∃ y, (x::xs).getLast? = some y := ⟨_, List.getLast?_cons⟩
    have e := (List.isChain_append.mp path).2.2 y hy (D.leaf a i) rfl
    have h := (D.leaf_adj a i y).mp (G.symmetric e.1)
    exact e.2 (Or.inl ⟨h,rfl⟩)

lemma all_cuttable (q : ℕ) (bound : q ≤ s+2) (hit : Meets G D) :
    Cuttable G.Adj q := by
  intro m c h
  obtain ⟨a,i,hi⟩ := first_port D hit h
  have card (f : ℕ → Fin (m+3))
      (hit : ∀ n, ∀ hn : n < s+2, c (f n) = D.port a ⟨n,hn⟩) : q ≤ m+3 := by
    have inj : Function.Injective (fun j : Fin (s+2) => f j.val) := by
      intro x y e
      have he := congrArg c e
      change c (f x.val) = c (f y.val) at he
      rw [hit _ x.isLt,hit _ y.isLt] at he
      exact D.port_inj _ he
    exact bound.trans (by simpa using Fintype.card_le_of_injective _ inj)
  have e : D.next a (0 : Fin (s+2)) = D.port a 1 := by
    simpa [Fin.ext_iff] using D.next_succ a 0 (by omega)
  rcases port_neighbors D h hi with h'|h'
  · have hit := chain_sequence D a (fun n => i + (n : Fin (m+3))) h (by simpa using hi)
      (by simpa [e] using h'.2)
      (by intro n; simpa only [Nat.cast_succ,← add_assoc,add_sub_cancel_right] using cycle_next h (i+(n:Fin (m+3))+1))
      (by intro n; simpa only [Nat.cast_succ,← add_assoc,add_sub_cancel_right] using cycle_ne (c := c) (i+(n:Fin (m+3))+1))
    refine ⟨card _ hit,i,fun j hj => ?_⟩
    rw [rotate_eq,hit _ (hj.trans_le bound)]
    exact ⟨_,port_bridge D _ _⟩
  · have hit := chain_sequence D a (fun n => i - (n : Fin (m+3))) h (by simpa using hi)
      (by simpa [e] using h'.2)
      (by intro n; simpa only [Nat.cast_succ,sub_add_eq_sub_sub,sub_add_cancel] using
        cycle_prev h (i-(n:Fin (m+3))-1))
      (by intro n; simpa only [Nat.cast_succ,sub_add_eq_sub_sub,sub_add_cancel] using
        (cycle_ne (c := c) (i-(n:Fin (m+3))-1)).symm)
    refine ⟨card _ hit,i - (Nat.cast (q-1) : Fin (m+3)),fun j hj => ?_⟩
    have he : i - (Nat.cast (q-1) : Fin (m+3)) + (j:Fin (m+3)) = i - (Nat.cast (q-1-j):Fin (m+3)) := by
      rw [Nat.cast_sub (show j ≤ q-1 by omega),sub_sub_eq_add_sub,sub_add_eq_add_sub]
    rw [rotate_eq,he,hit (q-1-j) (by omega)]
    exact ⟨_,port_bridge D _ _⟩

end ChainFamily

end CuttableEncodingProof
