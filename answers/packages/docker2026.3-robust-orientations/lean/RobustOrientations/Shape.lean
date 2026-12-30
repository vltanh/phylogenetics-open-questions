module

public import RobustOrientations.Main
public import Mathlib

public section

namespace RobustOrientations
open Finset

variable {V E : Type} (G : Graph V E) (n : ℕ)

theorem even_bipartite (h : (n+1) % 2 = 0) : (subdivide G n).Bipartite := by
  let c : SubVertex V E n → Bool := Sum.elim (fun _ => false)
    (fun p => decide ((p.2.val+1) % 2 = 1))
  have hc (e : E) (i : ℕ) (hi : i ≤ n+1) :
      c (vertex G n e i) = decide (i % 2 = 1) := by
    unfold vertex
    split
    · rename_i he
      simp [he,c]
    · split
      · simp [c,show i-1+1 = i by omega]
      · have he : i % 2 = 0 := by omega
        simp [c,he]
  refine ⟨c,?_⟩
  rintro ⟨e,i⟩
  change c (vertex G n e i.val) ≠ c (vertex G n e (i.val + 1))
  rw [hc e _ i.isLt.le,hc e _ i.isLt]
  intro he
  by_cases bit : i.val % 2 = 1
  · have h2 : (i.val+1) % 2 ≠ 1 := by omega
    simp [bit,h2] at he
  · have h2 : (i.val+1) % 2 = 1 := by omega
    simp [bit,h2] at he

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem degree_old (h : G.Simple) (v : V) :
    (subdivide G n).degree (Sum.inl v) = G.degree v := by
  unfold Graph.degree
  apply card_bij (fun p _ => p.1)
  · intro p hp
    have l := (mem_filter.mp hp).2
    rw [left_eq_old,right_eq_old] at l
    exact mem_filter.mpr ⟨mem_univ _,l.imp And.right And.right⟩
  · rintro ⟨e,i⟩ hp ⟨f,j⟩ hq eq
    change e=f at eq
    subst f
    have a := (mem_filter.mp hp).2
    have b := (mem_filter.mp hq).2
    rw [left_eq_old,right_eq_old] at a b
    congr 1
    apply Fin.ext
    have ne := h.1 e
    simp only at a b
    rcases a with ⟨ia,x⟩ | ⟨ia,x⟩ <;> rcases b with ⟨ib,y⟩ | ⟨ib,y⟩
    · exact ia.trans ib.symm
    · exact (ne (x.trans y.symm)).elim
    · exact (ne (y.trans x.symm)).elim
    · exact ia.trans ib.symm
  · intro e he
    rcases (mem_filter.mp he).2 with h | h
    · exact ⟨(e,0),mem_filter.mpr ⟨mem_univ _,Or.inl ((left_eq_old G n _ v).mpr ⟨rfl,h⟩)⟩,rfl⟩
    · exact ⟨(e,Fin.last n),mem_filter.mpr
        ⟨mem_univ _,Or.inr ((right_eq_old G n _ v).mpr ⟨rfl,h⟩)⟩,rfl⟩

theorem degree_new (e : E) (j : Fin n) :
    (subdivide G n).degree (Sum.inr (e,j)) = 2 := by
  unfold Graph.degree
  have hs : (univ.filter (fun p => (subdivide G n).left p = Sum.inr (e,j) ∨
      (subdivide G n).right p = Sum.inr (e,j))) = {(e,j.succ),(e,j.castSucc)} := by
    ext p
    rcases p with ⟨f,i⟩
    simp only [mem_filter,mem_univ,true_and,left_eq_inner,right_eq_inner,mem_insert,
      mem_singleton,Prod.mk.injEq,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
  rw [hs]
  simp [Fin.ext_iff]

variable [Fintype V]

omit [DecidableEq E] in
theorem degree_bound (h : G.Simple) (v : V) : G.degree v < Fintype.card V := by
  let endpt (e : E) := if G.left e = v then G.right e else G.left e
  have m : (univ.filter (fun e => G.left e = v ∨ G.right e = v)).card ≤
      (univ.erase v).card := by
    apply card_le_card_of_injOn endpt
    · intro e _
      apply mem_erase.mpr
      refine ⟨?_,mem_univ _⟩
      unfold endpt
      split
      · rename_i he
        exact fun he' => h.1 e (he.trans he'.symm)
      · assumption
    · intro a ha b hb heq
      apply h.2
      have i := (mem_filter.mp ha).2
      have j := (mem_filter.mp hb).2
      unfold endpt at heq
      split_ifs at heq with x y z
      · exact Or.inl ⟨x.trans y.symm,heq⟩
      · exact Or.inr ⟨x.trans (j.resolve_left y).symm,heq⟩
      · exact Or.inr ⟨heq,(i.resolve_left x).trans z.symm⟩
      · exact Or.inl ⟨heq,(i.resolve_left x).trans (j.resolve_left z).symm⟩
  exact lt_of_le_of_lt m (card_erase_lt_of_mem (mem_univ v))

omit [DecidableEq E] in
theorem handshaking (h : G.Simple) :
    ∑ v, G.degree v = 2 * Fintype.card E := by
  have one (e : E) :
      ∑ v : V, (if G.left e = v ∨ G.right e = v then 1 else (0 : ℕ)) = 2 := by
    have split (v : V) :
        (if G.left e = v ∨ G.right e = v then 1 else (0 : ℕ)) =
        (if G.left e = v then 1 else 0) + (if G.right e = v then 1 else 0) := by
      by_cases hl : G.left e = v
      · have hr : G.right e ≠ v := fun he => h.1 e (hl.trans he.symm)
        simp [hl,hr]
      · simp [hl]
    simp_rw [split]
    simp [sum_add_distrib]
  simp only [Graph.degree,card_filter]
  rw [sum_comm]
  simp [one,Nat.mul_comm]

omit [DecidableEq E] in
theorem cubic_surplus (h : G.Simple) (cubic : ∀ v, G.degree v = 3) (s : V) :
    Fintype.card V + 1 < Fintype.card E := by
  have hsize := degree_bound G h s
  rw [cubic] at hsize
  have twice := handshaking G h
  simp only [cubic,sum_const,card_univ,smul_eq_mul] at twice
  omega

end RobustOrientations
