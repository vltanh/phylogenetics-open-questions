module

public import TemporalTraversal.Potential

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

variable {U : Family X}

def mass (U : Family X) (w : List (Cluster X)) := (w.toFinset ∩ U).card

def total (U : Family X) : List (Cluster X) → ℕ
  | [] => 0
  | a :: w => mass U (a :: w) + total U w

lemma mass_omit (h : a ∉ U) : mass U (a :: w) = mass U w := by
  have e : (a :: w).toFinset ∩ U = w.toFinset ∩ U := by
    ext i;simp;grind
  exact congrArg Finset.card e

lemma Minimal.fused (g : Minimal U A) (i : a ∈ A) (j : b ∈ A) (ne : a ≠ b) :
    a ∪ b ∉ U := fun m => g.fuse i j ne _ m (Subset.refl _)

lemma visits_cons (U A : Family X) (s : List (Family X)) :
    visits U (A :: s) = (A ∩ U).card + visits U s := by simp [visits]

lemma visits_zero (g : Good (a :: w)) (h : Minimal U (a :: w).toFinset) (na : a ∉ U) :
    visits U (spine 0 (a :: w)) = total U w := by
  induction w generalizing a with
  | nil =>
    have e := mass_omit (w:=[]) na
    simp [mass] at e
    simp [spine,visits,total,e]
  | cons b t ih =>
    have z := h.fused (a:=a) (b:=b) (by simp) (by simp)
      (fun e => (List.nodup_cons.mp g.1).1 (by simp [e]))
    rw [tree_first,visits_cons,ih g.combine (h.step g.2 g.tree).1 z,total]
    exact congrArg (· + _) (mass_omit na)

lemma visits_spine (g : Good (a :: b :: w)) (h : Minimal U (a :: b :: w).toFinset)
    (na : a ∉ U) (nb : b ∉ U) (ok : k ≤ w.length) :
    visits U (spine k (a :: b :: w)) = total U w + mass U (w.drop k) := by
  induction k generalizing a b w with
  | zero =>
    rw [visits_zero g h na,total,mass_omit nb,List.drop_zero,Nat.add_comm]
  | succ k ih =>
    cases w with
    | nil => simp at ok
    | cons c w =>
      have n := g.1
      simp only [List.nodup_cons,List.mem_cons,not_or] at n
      have x := h.fused (by simp) (by simp) n.1.2.1
      have y := h.fused (by simp) (by simp) n.2.1.1
      rw [ret_first,visits_cons,ih g.pair (h.step g.2 g.retic).1 x y
        (Nat.le_of_succ_le_succ ok),total,List.drop_succ_cons,Nat.add_assoc]
      exact congrArg (· + _) ((mass_omit na).trans (mass_omit nb))

lemma mass_skip (h : ∀ a ∈ z, a ∉ U) :
    mass U (w ++ z) = mass U w := by
  have e : (w ++ z).toFinset ∩ U = w.toFinset ∩ U := by ext i;simp;grind
  exact congrArg Finset.card e

lemma total_none (h : ∀ a ∈ z, a ∉ U) : total U z = 0 := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have b : ∀ x ∈ z, x ∉ U := fun x i => h x (by simp [i])
    have e := mass_skip (w:=[]) b
    simp [mass] at e
    rw [total,ih b,mass_omit (h a (by simp)),Nat.add_zero]
    simpa [mass] using e

lemma total_tail (h : ∀ a ∈ z, a ∉ U) : total U (w ++ z) = total U w := by
  induction w with
  | nil => exact total_none h
  | cons a w ih =>
    rw [List.cons_append,total,total,ih]
    exact congrArg (· + _) (mass_skip (w:=a :: w) h)

lemma total_delay (h : ∀ a ∈ z, a ∉ U) :
    total U (z ++ w) = z.length * mass U w + total U w := by
  induction z with
  | nil => simp
  | cons a z ih =>
    have b : ∀ x ∈ z, x ∉ U := fun x i => h x (by simp [i])
    have e : mass U (z ++ w) = mass U w := by
      unfold mass
      have y : (z ++ w).toFinset = (w ++ z).toFinset := by simp [Finset.union_comm]
      rw [y];exact mass_skip b
    rw [List.cons_append,total,ih b,mass_omit (h a (by simp)),e,List.length_cons,Nat.succ_mul]
    omega

lemma drop_delay (h : ∀ a ∈ z, a ∉ U) (k : ℕ) :
    mass U ((w ++ z).drop k) ≤ mass U ((z ++ w).drop k) := by
  unfold mass
  apply card_le_card
  intro i g
  simp only [mem_inter,List.mem_toFinset,List.drop_append,List.mem_append] at g ⊢
  refine ⟨.inr ?_,g.2⟩
  have f := g.1.resolve_right (fun b => h i (List.drop_subset _ _ b) g.2)
  have e : w.drop k = (w.drop (k - z.length)).drop (k - (k - z.length)) := by
    rw [List.drop_drop,show k - z.length + (k - (k - z.length)) = k by omega]
  exact List.drop_subset _ _ (e ▸ f)

namespace Proof

/-- Block reversal forces a quadratic distance (`thm:lower`). -/
theorem block_lower {X : Type} [DecidableEq X] (a b : Cluster X)
    (w z : List (Cluster X)) (k : ℕ)
    (p : Private (a :: b :: (w ++ z)).toFinset) (d : (a :: b :: (w ++ z)).Nodup)
    (ok : k ≤ w.length + z.length) :
    InTier (a :: b :: (w ++ z)).toFinset k (spine k (a :: b :: (w ++ z))) ∧
    InTier (a :: b :: (w ++ z)).toFinset k (spine k (a :: b :: (z ++ w))) ∧
    ∀ n, Route (Free (a :: b :: (w ++ z)).toFinset) n
        (spine k (a :: b :: (w ++ z))) (spine k (a :: b :: (z ++ w))) →
      z.length * w.length ≤ 3*n := by
  have g : Good (a :: b :: (w ++ z)) := ⟨d,p⟩
  have j := g.change ((List.perm_append_comm.cons b).cons a)
  have e : (a :: b :: (z ++ w)).toFinset = (a :: b :: (w ++ z)).toFinset := by
    simp [Finset.union_comm]
  have x := g.spine_ok (k:=k) (by simp) (by simpa using ok)
  have y := j.spine_ok (k:=k) (by simp) (by simp;omega)
  rw [e] at y
  refine ⟨x,y,?_⟩
  intro n h
  have sub : w.toFinset ⊆ (a :: b :: (w ++ z)).toFinset := by
    intro i m; simp [List.mem_toFinset.mp m]
  have u := visits_length p sub (free_rev h)
  have s := (List.nodup_cons.mp (List.nodup_cons.mp d).2).2
  obtain ⟨nw,_,nd⟩ := List.nodup_append.mp s
  have excl (i) (m : i ∈ z) : i ∉ w.toFinset :=
    fun r => nd _ (List.mem_toFinset.mp r) _ m rfl
  have b' : b ∉ w.toFinset := fun i => (List.nodup_cons.mp (List.nodup_cons.mp d).2).1
    (by simp [List.mem_toFinset.mp i])
  have a' : a ∉ w.toFinset := fun i => (List.nodup_cons.mp d).1 (by simp [List.mem_toFinset.mp i])
  have m : mass w.toFinset w = w.length := by
    simp [mass,List.toFinset_card_of_nodup nw]
  rw [visits_spine g (minimal p sub) a' b' (by simpa using ok),
      visits_spine j (by rw [e];exact minimal p sub) a' b' (by simp;omega),
      total_tail excl,total_delay excl,m] at u
  have q := drop_delay (w:=w) excl k
  omega

end Proof
end TemporalTraversal
