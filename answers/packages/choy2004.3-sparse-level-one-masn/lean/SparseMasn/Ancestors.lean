module

public import SparseMasn.Size

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


def Depth (N : Network n v) (x : Fin v) (k : ℕ) : Prop :=
  (x = N.root ∧ k = 0) ∨ ∃ z, Follows N.Edge N.root (z ++ [x]) ∧ k = z.length + 1

theorem Depth.extend {k : ℕ} (p : N.Depth x k) (e : Follows N.Edge x (l ++ [y])) :
    N.Depth y (k + (l.length + 1)) := by
  rcases p with ⟨rfl,rfl⟩|⟨r,t,rfl⟩
  · exact .inr ⟨l,e,by simp⟩
  · refine .inr ⟨r ++ x :: l,?_,by simp;omega⟩
    rw [List.append_assoc]
    exact (Follows.cut _).mpr ⟨t,e⟩

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d
theorem depth_exists (x : Fin v) : ∃ k, N.Depth x k := by
  rcases root_path d x with h|⟨l,t⟩
  · exact ⟨0,.inl ⟨h.symm,rfl⟩⟩
  · exact ⟨_,.inr ⟨l,t,rfl⟩⟩

include lev
theorem ancestor_count (x : Fin v) (b : ℕ) (k : ∀ i, N.Depth x i → i ≤ b) :
    #(N.ancestors x) ≤ 2 * (b + 1) := by
  induction b using Nat.strong_induction_on generalizing x with
  | ind b ih =>
    by_cases root : x = N.root
    · have su : N.ancestors x ⊆ {x} := fun a e =>
        mem_singleton.mpr (anti d (mem_anc.mp e) (root.symm ▸ root_path d _))
      have z := card_le_card su
      rw [card_singleton] at z
      omega
    by_cases hh : N.Hybrid x
    · obtain ⟨s,l,m,p⟩ := gall_at d hh
      let r := max l.length m.length + 1
      have bound : ∀ i, N.Depth s i → i + r ≤ b := by
        intro i t
        have e := k _ (t.extend p.left)
        have f := k _ (t.extend p.right)
        unfold r; omega
      obtain ⟨i,pi⟩ := depth_exists d s
      have l₁ := bound i pi
      have l₂ : 0 < r := Nat.succ_pos _
      have l₃ := ih (b-r) (by omega) s (fun j pj => by have := bound j pj;omega)
      have su : N.ancestors x ⊆ insert x (N.ancestors s ∪ l.toFinset ∪ m.toFinset) := by
        intro a ha
        have t := p.route d lev (mem_anc.mp ha)
        simp only [mem_insert,mem_union,mem_anc,List.mem_toFinset]
        rcases t with u|(rfl|u|u)|u
        · exact .inl u
        · exact .inr (.inl (.inl (.refl _)))
        · exact .inr (.inl (.inr u))
        · exact .inr (.inr u)
        · exact .inr (.inl (.inl u))
      have t := le_trans (card_le_card su) (card_insert_le _ _)
      have a := card_union_le (N.ancestors s ∪ l.toFinset) m.toFinset
      have b' := card_union_le (N.ancestors s) l.toFinset
      have c := List.toFinset_card_le l
      have e := List.toFinset_card_le m
      unfold r at *
      omega
    · obtain ⟨q,ok⟩ := choice_exists d
      have e := ok x root
      have bound : ∀ i, N.Depth (q x) i → i + 1 ≤ b :=
        fun i p => k _ (p.extend (l := []) ⟨e,trivial⟩)
      obtain ⟨i,pi⟩ := depth_exists d (q x)
      have l₁ := bound i pi
      have l₂ := ih (b-1) (by omega) (q x) (fun j pj => by have := bound j pj;omega)
      have su : N.ancestors x ⊆ insert x (N.ancestors (q x)) := by
        intro a ha
        rcases (mem_anc.mp ha).last with e'|⟨z,w,f⟩
        · exact mem_insert.mpr (.inl e')
        · have h := parent_unique d hh f e
          exact mem_insert.mpr (.inr (mem_anc.mpr (h ▸ w)))
      have t := le_trans (card_le_card su) (card_insert_le _ _)
      omega

theorem depth_bound (x : Fin v) {b : ℕ} (short : N.HeightAtMost b) :
    #(N.ancestors x) ≤ 2 * (b + 1) := by
  apply ancestor_count d lev
  rintro i (⟨_,rfl⟩|⟨l,t,rfl⟩)
  · exact Nat.zero_le _
  · simpa using short _ t

end Network

end SparseMasn
