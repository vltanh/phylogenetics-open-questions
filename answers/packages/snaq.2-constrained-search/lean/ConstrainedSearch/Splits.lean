module

public import ConstrainedSearch.Local

@[expose] public section

namespace ConstrainedSearch

open Relation
variable {V H : Type}

lemma child_both (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (bin : N.binary) (x : Choice H) (v : V)
    (A B : Set V) (h : A.Nonempty) (no : ∀ a ∈ A, a ∉ B)
    (tips : ∀ b, b ∈ A ∨ b ∈ B → ∀ u, ¬N.arc x b u)
    (all : A ⊆ (T v).val x) (hit : ∃ b ∈ B, b ∈ (T v).val x)
    (low : ∀ w, N.arc x v w → ¬A ⊆ (T w).val x ∧ ¬B ⊆ (T w).val x) :
    ∃ w, cuts A B ((T w).val x) := by
  obtain ⟨b,bB,bv⟩ := hit
  have bv' : b ≠ v := by
    rintro rfl
    obtain ⟨a,aA⟩ := h
    rcases (local_step N T ok x b a).mp (all aA) with rfl|⟨w,e,_⟩
    · exact no _ aA bB
    exact tips b (.inr bB) w e
  obtain ⟨w,e,bw⟩ := ((local_step N T ok x v b).mp bv).resolve_left bv'
  obtain ⟨u,f,children⟩ := bin x v w e
  obtain ⟨a,aA,au⟩ := Set.not_subset.mp (low u f).1
  have aw : a ∈ (T w).val x := by
    rcases (local_step N T ok x v a).mp (all aA) with rfl|⟨t,g,at'⟩
    · exact (tips a (.inl aA) w e).elim
    rcases children t g with rfl|rfl
    · exact at'
    · exact (au at').elim
  exact ⟨w,⟨a,aA,aw⟩,⟨b,bB,bw⟩,low w e⟩

/-- `lem:cross` A missing split in a binary tree has a crossing quartet. -/
theorem crossing_witness (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (bin : N.binary) (root : N.rooted) (p : Pair V) (tax : N.taxa p)
    (a : p.left.Nonempty) (b : p.right.Nonempty) :
    binaryOn T p := by
  classical
  intro x absent
  let good (v : V) := p.left ⊆ (T v).val x ∨ p.right ⊆ (T v).val x
  have exists_rank : ∃ n, ∃ v, N.rank v = n ∧ good v := by
    obtain ⟨r,hr⟩ := root x
    exact ⟨_,r,rfl,.inl fun z _ => (sound N T ok x r z).mpr (hr z)⟩
  obtain ⟨v,rv,hv⟩ := Nat.find_spec exists_rank
  have low (w : V) (e : N.arc x v w) : ¬p.left ⊆ (T w).val x ∧ ¬p.right ⊆ (T w).val x := by
    have lt : N.rank w < Nat.find exists_rank := rv ▸ arc_rank N x e
    have ne : ¬good w := fun c => Nat.find_min exists_rank lt ⟨w,rfl,c⟩
    exact not_or.mp ne
  have wits : ∃ w, cuts p.left p.right ((T w).val x) := by
    rcases hv with u|u
    · apply child_both N T ok bin x v p.left p.right a tax.1
        (fun t m => tax.2 t m x) u _ low
      by_contra! f
      exact absent ⟨v,.inl ⟨u,f⟩⟩
    · have hit : ∃ z ∈ p.left, z ∈ (T v).val x := by
        by_contra! f
        exact absent ⟨v,.inr ⟨u,f⟩⟩
      obtain ⟨w,⟨r,l,i,j⟩⟩ := child_both N T ok bin x v p.right p.left b
        (fun t e f => tax.1 t f e) (fun t m => tax.2 t m.symm x) u hit
        (fun w e => (low w e).symm)
      exact ⟨w,l,r,j,i⟩
  obtain ⟨w,⟨s,sl,sw⟩,⟨u,ur,uw⟩,l,r⟩ := wits
  obtain ⟨t,tl,tw⟩ := Set.not_subset.mp l
  obtain ⟨z,zr,zw⟩ := Set.not_subset.mp r
  refine ⟨⟨{s,u},{t,z}⟩,⟨s,t,u,z,sl,tl,ur,zr,by simp,by simp,by simp,by simp⟩,w,
    .inl ⟨?_,?_⟩⟩
  · simp [Set.insert_subset_iff,sw,uw]
  · simp [tw,zw]

end ConstrainedSearch
