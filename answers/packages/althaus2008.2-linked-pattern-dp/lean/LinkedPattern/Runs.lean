module

public import LinkedPattern.Scores

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

abbrev Site := ℕ × ℕ
abbrev Runs := List (Site × ℕ)

def charge (prev : Option Bool) (k : Bool) : ℕ :=
  match prev with
  | none => 0
  | some s => if s = k then 0 else 1

def moves (prev : Option Bool) : List Bool → ℕ
  | [] => 0
  | k :: rest => charge prev k + moves (some k) rest

theorem moves_switches (k : Bool) (p : List Bool) :
    moves (some k) p = switches (k :: p) := by
  induction p generalizing k with
  | nil => rfl
  | cons x xs ih => rw [moves,ih,switches]; rfl

theorem moves_free (p : List Bool) : moves none p = switches p := by
  cases p with
  | nil => rfl
  | cons x xs => simp [moves,charge,moves_switches]

theorem moves_skip (c : Option Bool) (k : Bool) (p : List Bool) :
    moves c p ≤ moves c (k :: p) := by
  cases p with
  | nil => simp [moves]
  | cons x xs =>
    have h : charge c x ≤ charge c k + charge (some k) x := by
      cases c with
      | none => simp [charge]
      | some b => cases b <;> cases x <;> cases k <;> decide
    simp only [moves]
    omega

theorem moves_le {p q : List Bool} (s : p.Sublist q) (c : Option Bool) :
    moves c p ≤ moves c q := by
  induction s generalizing c with
  | slnil => exact le_rfl
  | cons k _ ih => exact (ih c).trans (moves_skip _ _ _)
  | cons_cons k _ ih => simp only [moves];exact Nat.add_le_add_left (ih _) _

theorem moves_rep (c : Option Bool) (k : Bool) (p : List Bool) {n : ℕ} (pos : 0 < n) :
    moves c (List.replicate n k ++ p) = moves c (k :: p) := by
  cases n with
  | zero => contradiction
  | succ n =>
    induction n generalizing c with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,moves,ih (some k) (Nat.succ_pos _)]
      simp [moves,charge]

def mutation (costs : List Site) (p : List Bool) := (costs.zipWith byParent p).sum
def weighted (runs : Runs) (p : List Bool) :=
  (runs.zipWith (fun r k => r.2 * byParent r.1 k) p).sum
def expandSites (runs : Runs) := runs.flatMap (fun r => List.replicate r.2 r.1)

theorem mutation_append {C D : List Site} {p q : List Bool} (e : p.length = C.length) :
    mutation (C ++ D) (p ++ q) = mutation C p + mutation D q := by
  simp [mutation,List.zipWith_append e.symm]

@[simp] theorem mutation_rep (n : ℕ) (x : Site) (k : Bool) :
    mutation (List.replicate n x) (List.replicate n k) = n * byParent x k := by
  simp [mutation,List.zipWith_replicate]

theorem cheap_rep (x : Site) (p : List Bool) (pos : 0 < p.length) :
    ∃ k ∈ p, p.length * byParent x k ≤ mutation (List.replicate p.length x) p := by
  have ne : p.toFinset.Nonempty := by
    obtain ⟨k,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    exact ⟨_,List.mem_toFinset.mpr m⟩
  obtain ⟨k,m,z⟩ := exists_min_image _ (byParent x) ne
  refine ⟨_,List.mem_toFinset.mp m,?_⟩
  clear m ne pos
  induction p with
  | nil => simp [mutation]
  | cons a p ih =>
    simp only [List.mem_toFinset,List.mem_cons] at z ih
    specialize ih (fun y h => z y (.inr h))
    have le := z a (.inl rfl)
    simp only [mutation,List.length_cons,List.replicate_succ,List.zipWith_cons_cons,
      List.sum_cons,Nat.succ_mul] at *
    omega

theorem pack_runs (r : Runs) (p : List Bool) (hw : ∀ t ∈ r, 0 < t.2)
    (len : p.length = (expandSites r).length) :
    ∃ q, q.length = r.length ∧ q.Sublist p ∧ weighted r q ≤ mutation (expandSites r) p := by
  induction r generalizing p with
  | nil => simp [weighted,mutation,expandSites]
  | cons x r ih =>
    have pos := hw x List.mem_cons_self
    have e : expandSites (x :: r) = List.replicate x.2 x.1 ++ expandSites r := rfl
    rw [e,List.length_append,List.length_replicate] at len
    have t : (p.take x.2).length = x.2 := by simp [len]
    obtain ⟨k,m,u⟩ := cheap_rep x.1 (p.take x.2) (by omega)
    rw [t] at u
    obtain ⟨q,d,s,v⟩ := ih (p.drop x.2) (fun y a => hw y (List.mem_cons_of_mem _ a))
      (by rw [List.length_drop];omega)
    refine ⟨k :: q,by simp [d],?_,?_⟩
    · simpa using (List.singleton_sublist.mpr m).append s
    rw [e,←List.take_append_drop x.2 p, mutation_append (t.trans List.length_replicate.symm)]
    exact Nat.add_le_add u v

theorem unpack_runs (r : Runs) (q : List Bool) (hw : ∀ t ∈ r, 0 < t.2)
    (len : q.length = r.length) :
    ∃ p, p.length = (expandSites r).length ∧ (∀ c, moves c p = moves c q) ∧
      mutation (expandSites r) p = weighted r q := by
  induction r generalizing q with
  | nil =>
    simp at len
    subst q
    exact ⟨[],rfl,fun _ => rfl,rfl⟩
  | cons x r ih =>
    cases q with
    | nil => simp at len
    | cons k q =>
      obtain ⟨p,d,s,v⟩ := ih q (fun y a => hw y (List.mem_cons_of_mem _ a)) (by simpa using len)
      have e : expandSites (x :: r) = List.replicate x.2 x.1 ++ expandSites r := rfl
      refine ⟨List.replicate x.2 k ++ p,by simp [e,d],?_,?_⟩
      · intro c
        rw [moves_rep c k p (hw x List.mem_cons_self),moves,moves,s]
      rw [e,mutation_append (by simp),mutation_rep,v]
      rfl

theorem linked_min (α : ℚ) (hα : 0 ≤ α) (C : List Site) :
    ∃ z, IsLeast (lengthCosts (linkedScore α C) C.length) z := by
  apply weighted_min hα
  · exact ⟨_,List.replicate _ false,List.length_replicate,rfl⟩
  rintro _ ⟨p,_,rfl⟩
  exact ⟨mutation C p,switches p,rfl⟩

theorem run_min (α : ℚ) (hα : 0 ≤ α) (r : Runs) (hw : ∀ t ∈ r, 0 < t.2) :
    ∃ z, IsLeast (lengthCosts (linkedScore α (expandSites r)) (expandSites r).length) z ∧
      IsLeast (lengthCosts (runScore α r) r.length) z := by
  obtain ⟨z,m⟩ := linked_min α hα (expandSites r)
  have back : lengthCosts (runScore α r) r.length ⊆
      lengthCosts (linkedScore α (expandSites r)) (expandSites r).length := by
    rintro _ ⟨q,len,rfl⟩
    obtain ⟨p,d,s,v⟩ := unpack_runs r q hw len
    refine ⟨p,d,?_⟩
    change (weighted r q : ℚ) + α * switches q = (mutation (expandSites r) p : ℚ) + α * switches p
    rw [v,←moves_free,←moves_free p,s]
  refine ⟨z,m,?_,fun _ h => m.2 (back h)⟩
  obtain ⟨p,d,rfl⟩ := m.1
  obtain ⟨q,l,s,v⟩ := pack_runs r p hw d
  refine ⟨q,l,le_antisymm (m.2 (back ⟨q,l,rfl⟩)) ?_⟩
  exact add_le_add (Nat.cast_le.mpr v) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by rw [←moves_free,←moves_free p];exact moves_le s _)) hα)

def keep (C : List Site) := C.filter fun x => decide (x ≠ (0,0))

theorem drop_zero (C : List Site) (p : List Bool) (len : p.length = C.length) :
    ∃ q, q.length = (keep C).length ∧ q.Sublist p ∧ mutation (keep C) q = mutation C p := by
  induction C generalizing p with
  | nil =>
    simp at len
    subst p
    exact ⟨[],rfl,.refl _,rfl⟩
  | cons x C ih =>
    cases p with
    | nil => simp at len
    | cons k p =>
      obtain ⟨q,d,s,v⟩ := ih p (by simpa using len)
      by_cases e : x = (0,0)
      · subst x
        refine ⟨q,d,s.cons k,?_⟩
        change mutation (keep C) q = byParent (0,0) k + mutation C p
        rw [v];cases k <;> simp [byParent]
      have z : keep (x :: C) = x :: keep C := by simp [keep,e]
      refine ⟨k :: q,by simp [z,d],s.cons_cons k,?_⟩
      rw [z]
      exact congrArg (byParent x k + ·) v

theorem fill_zero (c : Option Bool) (C : List Site) (q : List Bool)
    (len : q.length = (keep C).length) :
    ∃ p, p.length = C.length ∧ moves c p = moves c q ∧ mutation C p = mutation (keep C) q := by
  induction C generalizing q c with
  | nil =>
    simp [keep] at len
    subst q
    exact ⟨[],rfl,rfl,rfl⟩
  | cons x C ih =>
    by_cases e : x = (0,0)
    · subst x
      let k := c.getD (q.headD false)
      obtain ⟨p,d,s,v⟩ := ih (some k) q len
      refine ⟨k :: p,by simp [d],?_,?_⟩
      · rw [moves,s]
        cases c <;> cases q <;> simp [moves,k,charge]
      change byParent (0,0) k + mutation C p = mutation (keep C) q
      rw [v];cases k <;> simp [byParent]
    have z : keep (x :: C) = x :: keep C := by simp [keep,e]
    rw [z] at len
    cases q with
    | nil => simp at len
    | cons k q =>
      obtain ⟨p,d,s,v⟩ := ih (some k) q (by simpa using len)
      refine ⟨k :: p,by simp [d],?_,?_⟩
      · rw [moves,moves,s]
      rw [z];exact congrArg (byParent x k + ·) v

theorem zero_min (α : ℚ) (hα : 0 ≤ α) (C : List Site) :
    ∃ z, IsLeast (lengthCosts (linkedScore α C) C.length) z ∧
      IsLeast (lengthCosts (linkedScore α (keep C)) (keep C).length) z := by
  obtain ⟨z,m⟩ := linked_min α hα C
  have back : lengthCosts (linkedScore α (keep C)) (keep C).length ⊆
      lengthCosts (linkedScore α C) C.length := by
    rintro _ ⟨q,len,rfl⟩
    obtain ⟨p,d,s,v⟩ := fill_zero none C q len
    refine ⟨p,d,?_⟩
    change (mutation (keep C) q : ℚ) + α * switches q = (mutation C p : ℚ) + α * switches p
    rw [v,←moves_free,←moves_free p,s]
  refine ⟨z,m,?_,fun _ h => m.2 (back h)⟩
  obtain ⟨p,d,rfl⟩ := m.1
  obtain ⟨q,l,s,v⟩ := drop_zero C p d
  refine ⟨q,l,le_antisymm (m.2 (back ⟨q,l,rfl⟩)) ?_⟩
  exact add_le_add (Nat.cast_le.mpr v.le) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by rw [←moves_free,←moves_free p];exact moves_le s _)) hα)

end
end LinkedPattern
