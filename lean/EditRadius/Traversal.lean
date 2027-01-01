module

public import EditRadius.Scan

@[expose] public noncomputable section

namespace EditRadius

namespace Insertion

open List

variable {f : Family} {w x t : Word} {cap j : ℕ}

theorem anchor_mem (h : f ≠ []) : anchor f ∈ f := by
  let pick := fun a t : Word => if a.length < t.length then t else a
  have fold (l : Family) (a) : l.foldl pick a = a ∨ l.foldl pick a ∈ l := by
    induction l generalizing a with
    | nil => simp
    | cons t l ih =>
      rw [foldl_cons,mem_cons]
      rcases ih (pick a t) with eq|m
      · rw [eq]
        unfold pick; split <;> simp
      exact .inr (.inr m)
  cases f with
  | nil => contradiction
  | cons a l =>
    have eq : pick [] a = a := by cases a <;> simp [pick]
    change (a::l).foldl pick [] ∈ a::l
    rw [foldl_cons,eq,mem_cons]
    exact fold l a

theorem anchor_ext (h : covers f x) : anchor f <+ x := by
  by_cases e : f = []
  · simp [e,anchor]
  exact h _ (anchor_mem e)

theorem minimum_le (h : t ∈ f) : shortestLength f ≤ t.length := by
  suffices ∀ a, f.foldl (fun acc v => min acc v.length) a ≤ t.length from this _
  have aux (l : Family) (a) : l.foldl (fun acc v => min acc v.length) a ≤ a := by
    induction l generalizing a with
    | nil => simp
    | cons v l ih => exact (ih _).trans (min_le_left ..)
  induction f with
  | nil => simp at h
  | cons v l ih =>
    intro a
    rw [foldl_cons]
    rcases mem_cons.mp h with rfl|b
    · exact (aux _ _).trans (min_le_right ..)
    exact ih b _

theorem found_iff : missing f w = none ↔ covers f w := by
  simp [missing,covers,find?_eq_none]

theorem missing_spec (h : missing f w = some t) : t ∈ f ∧ ¬ t <+ w := by
  unfold missing at h
  exact ⟨mem_of_find?_eq_some h,by simpa using find?_some h⟩

theorem visit_ok (h : visit f cap j w = some x) :
    w <+ x ∧ x.length ≤ w.length + j ∧ covers f x := by
  induction j generalizing w with
  | zero =>
    cases e : missing f w
    · simp [visit,e] at h
      subst x
      exact ⟨Sublist.refl _,le_rfl,found_iff.mp e⟩
    simp [visit,e] at h
  | succ j ih =>
    cases e : missing f w with
    | none =>
      simp [visit,e] at h
      subst x
      exact ⟨Sublist.refl _,by omega,found_iff.mp e⟩
    | some t =>
      simp only [visit,e] at h
      obtain ⟨l,v,r,eq,hv,_⟩ := findSome?_eq_some_iff.mp h
      obtain ⟨sub,len⟩ := candidate_insertion cap w t v (by rw [eq];simp)
      obtain ⟨z,b,c⟩ := ih hv
      exact ⟨sub.trans z,by omega,c⟩

/-- **Theorem A** (`ext:insert`). The returned word is a common supersequence within the cap. -/
theorem returned_witness (f : Family) (cap : Nat) (x : Word) (hx : solve f cap = some x) :
    x.length ≤ cap ∧ covers f x := by
  by_cases short : cap < (anchor f).length
  · simp [solve,short] at hx
  simp only [solve,short,ite_false] at hx
  obtain ⟨_,b,c⟩ := visit_ok hx
  exact ⟨by omega,c⟩

theorem tree_step (a d : ℕ) : treeBound a (d+1) = 1 + a*treeBound a d := by
  unfold treeBound
  rw [range_succ_eq_map,map_cons,sum_cons,pow_zero,map_map,←sum_map_mul_left]
  simp [Function.comp_def,pow_succ']

theorem size_limit (f : Family) (cap j : ℕ) (w) :
    nodes f cap j w ≤ treeBound (cap - shortestLength f + 1) j := by
  induction j generalizing w with
  | zero => simp [nodes,treeBound]
  | succ j ih =>
    let a := cap - shortestLength f + 1
    rw [tree_step]
    cases e : missing f w with
    | none => simp [nodes,e]
    | some t =>
      rw [nodes,e]
      apply Nat.add_le_add_left
      have k := minimum_le (missing_spec e).1
      have c := candidate_count cap w t
      have l : (candidates cap w t).length ≤ a := by unfold a;omega
      have bound := sum_le_length_nsmul ((candidates cap w t).map (nodes f cap j)) (treeBound a j)
        (by intro v hv; obtain ⟨u,_,rfl⟩ := mem_map.mp hv;exact ih _)
      rw [smul_eq_mul,length_map] at bound
      exact bound.trans (Nat.mul_le_mul_right _ l)

/-- **Theorem A** (`ext:insert`). Geometric sum bound for the direct insertion search tree. -/
theorem node_bound (f : Family) (cap : Nat) (_h : (anchor f).length ≤ cap) :
    nodes f cap (cap - (anchor f).length) (anchor f) ≤
      treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) :=
  size_limit f cap _ _

end Insertion

end EditRadius
