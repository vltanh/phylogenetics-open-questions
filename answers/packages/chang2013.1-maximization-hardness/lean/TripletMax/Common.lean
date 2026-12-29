module

public import TripletMax.Comb
public import TripletMax.Minus

@[expose] public section

namespace TripletMax

open Finset
variable {t g : Tree} {A B X V : Clade} {e : ℕ × ℕ} {z : ℕ}
variable {E : Edges} {L : List ℕ} {x y b : ℕ}

theorem reverse_position (nd : L.Nodup) (hx : x ∈ L) :
    L.idxOf x + L.reverse.idxOf x + 1 = L.length := by
  induction L with
  | nil => simp at hx
  | cons u R ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    rw [List.reverse_cons,List.length_cons]
    by_cases e : u = x
    · subst u
      rw [List.idxOf_cons_self,List.idxOf_append_of_notMem (by simpa using h),
        List.idxOf_cons_self,List.length_reverse]
      omega
    · have s := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      rw [List.idxOf_cons_ne _ e,List.idxOf_append_of_mem (by simp [s])]
      have k := ih n s
      omega

theorem ordered_cherry (ht : WellFormed t) (q : Triple) (r : Resolution)
    (hq : q.labels ⊆ leaves t) (m : OrderModel t (L ++ [z]))
    (hz : z ∉ L) (hx : x ∈ L) (hy : y ∈ L)
    (eq : cherry q r = {z,x}) (out : outgroup q r = y)
    (h : L.idxOf y < L.idxOf x) : r = induced t q := by
  have whole : q.labels = ({z,x} : Clade) ∪ {y} := by
    rw [← eq,← out]
    cases r <;> ext i <;> simp [Triple.labels,cherry,outgroup] <;> grind
  have a := hq (show z ∈ q.labels by simp [whole])
  have u := hq (show x ∈ q.labels by simp [whole])
  have v := hq (show y ∈ q.labels by simp [whole])
  have dep (i : ℕ) (hi : i ∈ L) (hu : i ∈ leaves t) :
      depth t {z,i} = L.idxOf i := by
    rw [m.2 _ a _ hu (fun e => hz (e ▸ hi)),earlier,List.idxOf_append_of_notMem hz,
      List.idxOf_append_of_mem hi,List.idxOf_cons_self]
    have le := List.idxOf_lt_length_of_mem hi
    omega
  have p : depth t q.labels ≤ depth t {z,y} := by
    exact (lca_prefix ht (by simp) (by simp [whole,insert_subset_iff])).length_le
  rw [dep _ hy v] at p
  have ne : lca t (cherry q r) ≠ lca t q.labels := by
    intro bad
    have same : depth t (cherry q r) = depth t q.labels := congrArg List.length bad
    rw [eq,dep _ hx u] at same
    omega
  have d := dup_eq_mismatch t q r ht hq
  rw [dup_eq_root _ _ _ ht hq,ite_eq_right ne] at d
  split at d
  · assumption
  · contradiction

theorem anchored_pair (q : Triple) (r : Resolution) (h : z ∈ cherry q r) :
    ∃ u ∈ q.labels, ∃ v ∈ q.labels, z ≠ u ∧ z ≠ v ∧ u ≠ v ∧
      cherry q r = {z,u} ∧ outgroup q r = v := by
  have ab := ne_of_lt q.hab
  have ac := ne_of_lt (lt_trans q.hab q.hbc)
  have bc := ne_of_lt q.hbc
  cases r <;> simp only [cherry,mem_insert,mem_singleton] at h <;>
    rcases h with rfl|rfl
  · exact ⟨q.b,by simp [Triple.labels],q.c,by simp [Triple.labels],ab,ac,bc,rfl,rfl⟩
  · exact ⟨q.a,by simp [Triple.labels],q.c,by simp [Triple.labels],Ne.symm ab,bc,ac,
      by ext; simp [cherry,or_comm],rfl⟩
  · exact ⟨q.c,by simp [Triple.labels],q.b,by simp [Triple.labels],ac,ab,Ne.symm bc,rfl,rfl⟩
  · exact ⟨q.a,by simp [Triple.labels],q.b,by simp [Triple.labels],Ne.symm ac,Ne.symm bc,ab,
      by ext; simp [cherry,or_comm],rfl⟩
  · exact ⟨q.c,by simp [Triple.labels],q.a,by simp [Triple.labels],bc,Ne.symm ab,
      Ne.symm ac,rfl,rfl⟩
  · exact ⟨q.b,by simp [Triple.labels],q.a,by simp [Triple.labels],Ne.symm bc,
      Ne.symm ac,Ne.symm ab,by ext; simp [cherry,or_comm],rfl⟩

theorem opposed (P : Profile) (h : ∀ u ∈ P, z ∈ cherry u.taxa u.resolution)
    (nd : L.Nodup) (hz : z ∉ L) (ht : On (insert z L.toFinset) t)
    (hg : On (insert z L.toFinset) g)
    (m : OrderModel t (L ++ [z])) (r : OrderModel g (L.reverse ++ [z]))
    (sub : usedTaxa P ⊆ insert z L.toFinset) :
    P.length ≤ agreement t P + agreement g P := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons u P ih =>
    rw [usedTaxa] at sub
    obtain ⟨first,tail⟩ := union_subset_iff.mp sub
    have rest := ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu)) tail
    obtain ⟨x,hx,y,hy,zx,zy,xy,eq,out⟩ := anchored_pair _ _ (h u (by simp))
    have a : x ∈ L := List.mem_toFinset.mp ((mem_insert.mp (first hx)).resolve_left
      (Ne.symm zx))
    have d : y ∈ L := List.mem_toFinset.mp ((mem_insert.mp (first hy)).resolve_left
      (Ne.symm zy))
    have one : u.resolution = induced t u.taxa ∨ u.resolution = induced g u.taxa := by
      by_cases le : L.idxOf y < L.idxOf x
      · exact .inl (ordered_cherry ht.1 _ _ (first.trans ht.2.symm.subset) m hz a d eq out le)
      · have rev := reverse_position nd a
        have nxt := reverse_position nd d
        have no : L.idxOf x ≠ L.idxOf y := fun f => xy ((List.idxOf_inj a).mp f)
        exact .inr (ordered_cherry hg.1 _ _ (first.trans hg.2.symm.subset) r
          (by simpa using hz) (by simpa using a) (by simpa using d) eq out (by omega))
    rw [List.length_cons,agreement,agreement]
    split_ifs <;> first | omega | tauto

/-- `cor:anchored` A rooted caterpillar displays at least half of a profile with a common cherry taxon. -/
theorem anchored_half (P : Profile) (z : ℕ) (live : z ∈ usedTaxa P)
    (h : ∀ u ∈ P, z ∈ cherry u.taxa u.resolution) :
    ∃ t, Feasible P t ∧ Caterpillar t ∧ P.length ≤ 2 * agreement t P := by
  let L := ((usedTaxa P).erase z).sort (· ≤ ·)
  have nd := sort_nodup ((usedTaxa P).erase z) (· ≤ ·)
  have eq : insert z L.toFinset = usedTaxa P := by simp [L,live]
  have hz : z ∉ L := by simp [L]
  have realize (R : List ℕ) (d : R.Nodup) (n : z ∉ R) (lab : R.toFinset = L.toFinset) :
      ∃ t, On (insert z L.toFinset) t ∧ Caterpillar t ∧ OrderModel t (R ++ [z]) := by
    have a : orderOn (insert z L.toFinset) (R ++ [z]) := by
      refine ⟨List.nodup_append_comm.mpr (by simp [d,n]),by simp [lab]⟩
    obtain ⟨t,ht,k,m⟩ := order_exists a (by simp)
    exact ⟨t,ht,(optimal_comb ht.1).mp (by rwa [ht.2]),m⟩
  obtain ⟨s,hs,cs,p⟩ := realize L nd hz rfl
  obtain ⟨r,hr,cr,q⟩ := realize L.reverse (List.nodup_reverse.mpr nd)
    (by simpa using hz) List.toFinset_reverse
  have v := opposed P h nd hz hs hr p q eq.symm.subset
  by_cases left : P.length ≤ 2 * agreement s P
  · exact ⟨s,⟨hs.1,hs.2.trans eq⟩,cs,left⟩
  · exact ⟨r,⟨hr.1,hr.2.trans eq⟩,cr,by omega⟩

end TripletMax
