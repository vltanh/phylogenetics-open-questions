module
public import CherryDeficit.Cover
@[expose] public noncomputable section
namespace CherryDeficit
open List

def bundle (l s : List ℕ) (a : ℕ) := s.filter fun v => l.count v == a

def legal (l d : List ℕ) (b : ℕ) (p : Edge) :=
  2*b ≤ p.2 ∧ (if l.count p.1 = 1 then ∃ j, j ≤ b+d.length ∧ p.2 = 2*j
    else ∃ k, d[k]? = some p.1 ∧ p.2 = 2*(b+k)+1)

def inOrder (l u : List ℕ) (p q : Edge) :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ l.count p.1 = 1 ∧ l.count q.1 = 1 ∧ [p.1,q.1] <+ u)

theorem stamp (l s : List ℕ) (h : ∀ v ∈ s, l.count v = 1 ∨ l.count v = 2) (b : ℕ) :
    ∃ t : List Edge, t.map Prod.fst = s ∧ (∀ p ∈ t, legal l (bundle l s 2) b p) ∧
      t.Pairwise (inOrder l (bundle l s 1)) := by
  induction s generalizing b with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons v s ih =>
    have tail := fun w m => h w (mem_cons_of_mem v m)
    rcases h v (mem_cons_self ..) with e|e
    · obtain ⟨t,m,g,a⟩ := ih tail b
      have d : bundle l (v :: s) 2 = bundle l s 2 := by simp [bundle,e]
      have u : bundle l (v :: s) 1 = v :: bundle l s 1 := by simp [bundle,e]
      rw [d,u]
      refine ⟨(v,2*b)::t,by simp [m],?_,pairwise_cons.mpr ⟨?_,?_⟩⟩
      · intro p mp
        rcases mem_cons.mp mp with rfl|r
        · simp [legal,e]
        exact g _ r
      · intro p mp
        have w := g p mp
        rcases w.1.eq_or_lt with eq|lt
        · have c : l.count p.1 = 1 := by
            by_contra z
            obtain ⟨k,_,q⟩ := (ite_eq_right z).mp w.2
            omega
          have j : p.1 ∈ s := m ▸ (mem_map.mpr ⟨p,mp,rfl⟩ : p.1 ∈ t.map Prod.fst)
          exact .inr ⟨eq,e,c,.cons_cons _ (singleton_sublist.mpr
            (mem_filter.mpr ⟨j,by simp [c]⟩))⟩
        exact .inl lt
      apply a.imp
      rintro x y (lt|⟨q,r,z,w⟩)
      · exact .inl lt
      exact .inr ⟨q,r,z,w.cons _⟩
    obtain ⟨t,m,g,a⟩ := ih tail (b+1)
    have d : bundle l (v :: s) 2 = v :: bundle l s 2 := by simp [bundle,e]
    have u : bundle l (v :: s) 1 = bundle l s 1 := by simp [bundle,e]
    rw [d,u]
    refine ⟨(v,2*b+1)::t,by simp [m],?_,pairwise_cons.mpr ⟨?_,a⟩⟩
    · intro p mp
      rcases mem_cons.mp mp with rfl|r
      · refine ⟨by simp,?_⟩
        simp only [e,show ¬(2:ℕ) = 1 by decide,ite_false]
        exact ⟨0,rfl,rfl⟩
      obtain ⟨lo,j⟩ := g p r
      refine ⟨by omega,?_⟩
      split at j
      next c =>
        rw [ite_eq_left c]
        obtain ⟨i,hi,a⟩ := j
        exact ⟨i,by rw [length_cons];omega,a⟩
      next c =>
        rw [ite_eq_right c]
        obtain ⟨i,hi,a⟩ := j
        exact ⟨i+1,hi,by omega⟩
    intro p mp
    have := (g p mp).1
    exact .inl (show 2*b+1 < p.2 by omega)

theorem mark_unique (t : List Edge) (v n : ℕ) (a : (v,n) ∈ t)
    (c : (t.map Prod.fst).count v = 1) (z) (m : (v,z) ∈ t) : n = z := by
  induction t with
  | nil => simp at m
  | cons w t ih =>
    rw [map_cons,count_cons] at c
    by_cases e : w.1 = v
    · have k : v ∉ t.map Prod.fst := count_eq_zero.mp (by simp [e] at c;omega)
      have f (j) (h : (v,j) ∈ w::t) : (v,j) = w :=
        (mem_cons.mp h).resolve_right fun p => k (mem_map.mpr ⟨_,p,rfl⟩)
      exact (Prod.mk.inj ((f n a).trans (f z m).symm)).2
    have f (j) (h : (v,j) ∈ w::t) : (v,j) ∈ t :=
      (mem_cons.mp h).resolve_left fun p => e (congrArg Prod.fst p.symm)
    exact ih (f n a) (by simpa [e] using c) (f z m)

end CherryDeficit
