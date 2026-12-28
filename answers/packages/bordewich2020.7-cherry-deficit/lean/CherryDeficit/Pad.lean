module
public import CherryDeficit.Spare
@[expose] public noncomputable section
namespace CherryDeficit
open List

variable {X : Finset ℕ} {o : List ℕ} {x y : ℕ}

def load (X : Finset ℕ) (s : ℕ → List ℕ) (y : ℕ) := ∑ u ∈ X, (s u).count y

def fillers (X : Finset ℕ) (s : ℕ → List ℕ) (x : ℕ) :=
  (X.erase x).toList.flatMap fun y => List.replicate (2-load X s y) y

theorem head_rank (e : o.head? = some x) : o.idxOf x = 0 := by
  obtain ⟨s,rfl⟩ := head?_eq_some_iff.mp e
  simp

theorem first_rank (e : o.head? = some x) (ne : y ≠ x) : o.idxOf x < o.idxOf y := by
  obtain ⟨s,rfl⟩ := head?_eq_some_iff.mp e
  simp [Ne.symm ne]

theorem fill_count (s : ℕ → List ℕ) (m : y ∈ X) :
    (fillers X s x).count y = if y = x then 0 else 2-load X s y := by
  unfold fillers
  have aux (l : List ℕ) (n : l.Nodup) :
      (l.flatMap fun t => List.replicate (2-load X s t) t).count y =
        if y ∈ l then 2-load X s y else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨p,q⟩ := nodup_cons.mp n
      by_cases e : a = y
      · subst a; simp [ih q,p]
      simp [ih q,count_replicate,e,Ne.symm e]
  rw [aux _ (Finset.nodup_toList _)]
  by_cases e : y = x <;> simp [m,e]

theorem increase {s : ℕ → List ℕ} (n : o.Nodup) (tax : o.toFinset = X) (e : o.head? = some x)
    (ok : ∀ u ∈ X, ∀ v ∈ s u, v ∈ X ∧ o.idxOf u < o.idxOf v)
    (cap : ∀ v ∈ X, load X s v ≤ 2) :
    ∃ D, Valid X D ∧ D.order = o ∧ ∀ u, s u <+ D.slots u := by
  have m : x ∈ X := by rw [←tax,mem_toFinset];exact mem_of_mem_head? e
  let slots := fun u => s u ++ if u = x then fillers X s x else []
  refine ⟨⟨o,slots⟩,⟨n,tax,?_,?_⟩,rfl,fun _ => sublist_append_left ..⟩
  · intro u hu v hv
    rcases mem_append.mp hv with p|p
    · exact ok u hu v p
    change v ∈ (if u = x then fillers X s x else []) at p
    split at p
    next g =>
      subst u
      obtain ⟨w,l,h⟩ := mem_flatMap.mp p
      have r : v = w := (mem_replicate.mp h).2
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp l)
      subst v
      exact ⟨m,first_rank e ne⟩
    simp at p
  intro y hy
  have eq : (∑ u ∈ X, (slots u).count y) = load X s y + (fillers X s x).count y := by
    simp only [slots,count_append,Finset.sum_add_distrib,load]
    congr 1
    rw [Finset.sum_eq_single_of_mem x m (fun u _ ne => by simp [ne])]
    simp
  change (∑ u ∈ X, (slots u).count y) = if o.head? = some y then 0 else 2
  rw [eq,fill_count s hy,e]
  by_cases t : y = x
  · subst y
    have z : load X s x = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply count_eq_zero.mpr
      intro k
      have a := (ok _ hu _ k).2
      rw [head_rank e] at a;omega
    simp [z]
  simp [t,Ne.symm t,Nat.add_sub_of_le (cap y hy)]

end CherryDeficit
