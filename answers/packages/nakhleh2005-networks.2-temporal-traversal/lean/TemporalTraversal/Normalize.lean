module

public import TemporalTraversal.Slide

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma arrange (p : Private A) (q : Step e A B) (h : Good w) (hw : w.toFinset = A)
    (ok : k ≤ B.card - 2) (limit : k + credit e ≤ A.card - 2) :
    ∃ z, Good z ∧ z.toFinset = B ∧ Path A (k+credit e) (22 * A.card)
      (A :: spine k z) (spine (k+credit e) w) := by
  have len : A.card = w.length := hw ▸ h.count
  have width := (Proof.step_private _ _ _ p q).2
  rcases q.unpack p with ⟨a,d,t,rfl,g,ea,eb⟩|⟨a,b,c,t,rfl,g,ea,eb⟩
  · rw [credit,Nat.add_zero] at limit ⊢
    obtain ⟨l,j,el,b⟩ := g.splitTwo h (ea.symm.trans hw.symm) (k:=k) (by omega)
    have eq := el.trans hw
    have eq' : ((a ∪ d) :: l).toFinset = B := by
      rw [eb]
      have u : (a :: d :: l).toFinset = (a :: d :: t).toFinset := eq.trans ea
      obtain ⟨⟨ad,na⟩,nd,_⟩ := by simpa only [List.nodup_cons,List.mem_cons,not_or] using g.1
      obtain ⟨⟨_,la⟩,ld,_⟩ := by simpa only [List.nodup_cons,List.mem_cons,not_or] using j.1
      ext i
      have s : i = a ∨ i = d ∨ i ∈ l ↔ i = a ∨ i = d ∨ i ∈ t := by
        simpa using (show i ∈ (a :: d :: l).toFinset ↔ i ∈ (a :: d :: t).toFinset by rw [u])
      simp;grind
    obtain ⟨z,y,ey,f⟩ := extend_tree j (k:=k) (by rw [←j.combine.count,eq'];exact ok)
    rw [eq] at f
    rw [hw] at b
    have lsize : A.card = l.length + 2 := by rw [←eq,j.count]; rfl
    exact ⟨z,y,ey.trans eq',(f.join b.rev).slack (by omega)⟩
  · rw [credit] at limit ⊢
    obtain ⟨l,j,el,b'⟩ := g.splitTwo h (ea.symm.trans hw.symm) (k:=k+1) (by omega)
    have mc : c ∈ A := by rw [ea];simp
    have nc : c ∉ [a,b] := by
      have v := g.1
      simp only [List.nodup_cons,List.mem_cons,not_or] at v
      simp [Ne.symm v.1.2.1,Ne.symm v.2.1.1]
    obtain ⟨z,y,ey,f⟩ := pull (t:=[a,b]) (w:=l) j (el.trans hw) mc nc limit
    change Good (a :: b :: c :: z) at y
    change (a :: b :: c :: z).toFinset = A at ey
    have et : z.toFinset = t.toFinset := by
      have u := ey.trans ea
      have v := g.1
      have v' := y.1
      simp only [List.nodup_cons,List.mem_cons,not_or] at v v'
      ext i
      have s : i = a ∨ i = b ∨ i = c ∨ i ∈ z ↔ i = a ∨ i = b ∨ i = c ∨ i ∈ t := by
        simpa using (show i ∈ (a :: b :: c :: z).toFinset ↔ i ∈ (a :: b :: c :: t).toFinset by rw [u])
      simp;grind
    refine ⟨_,y.pair,by rw [eb];simp only [List.toFinset_cons,et],?_⟩
    rw [hw] at b'
    have x : Path A (k+1) (5*A.card+2*(k+1)) (spine (k+1) (a :: b :: l))
       (spine (k+1) (a :: b :: c :: z)) := f
    rw [ret_first,ey] at x
    exact (Path.rev (b'.join x)).slack (by omega)

lemma count_event (e : Event) (t : List Event) :
    (e :: t).count .reticulation = t.count .reticulation + credit e := by
  cases e <;> simp [credit]

lemma normalize {es : List Event} (p : Private A) (c : Completed A es s)
    (h : Good w) (hw : w.toFinset = A) :
    Path A (es.count .reticulation) (11 * (A.card * (A.card + 1))) s
      (spine (es.count .reticulation) w) := by
  induction c generalizing w with
  | done a =>
    have len : w.length = 1 := by rw [←h.count,hw];simp
    obtain ⟨a',rfl⟩ := List.length_eq_one_iff.mp len
    simp at hw
    subst a'
    rw [spine]
    exact .stay ..
  | @cons A B e es tail step rest ih =>
    obtain ⟨q,num⟩ := Proof.step_private _ _ _ p step
    have lim := (Completed.cons step rest).limit p
    rw [count_event] at lim ⊢
    obtain ⟨z,g,b,f⟩ := arrange p step h hw (rest.limit q) lim
    have y := (ih q g b).pre step
    exact (y.join f).slack (by
      rw [num,Nat.succ_mul B.card (B.card+1+1),Nat.mul_succ B.card (B.card+1)]
      omega)

lemma tiers_to_spine (p : Private A) (c : InTier A k s) :
    Path A k (11 * (A.card * (A.card + 1))) s (spine k A.toList) := by
  obtain ⟨es,h,rfl⟩ := c
  exact normalize p h ⟨nodup_toList _,by simpa⟩ (by simp)

namespace Proof

/-- A route of quadratic length in every feasible tier (`thm:diameter`). -/
theorem quadratic_route {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (c d : List (Family X)) (hA : Private A)
    (hc : InTier A k c) (hd : InTier A k d) :
    Path A k (22 * (A.card * (A.card + 1))) c d := by
  exact ((tiers_to_spine hA hc).join (tiers_to_spine hA hd).rev).slack (by omega)

/-- Connectivity for a prescribed reticulation count (`cor:connected`). -/
theorem fixed_tier_connected {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (c d : List (Family X)) (hA : Private A)
    (hc : InTier A k c) (hd : InTier A k d) :
    Relation.ReflTransGen (TierMove A k) c d := by
  exact (quadratic_route A k c d hA hc hd).within

end Proof
end TemporalTraversal
