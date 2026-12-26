module
public import CherryDeficit.Tracks
@[expose] public noncomputable section
namespace CherryDeficit
open List
variable {X : Finset ℕ} {N : Network} (P : Tracks X N)

def spare := N.arcs.filter fun e => e.2 ≠ P.next e.1
def chronological := byScore (spare P).toList fun e => P.height e.1
def serial := byScore X.toList fun x => P.height (P.top x)

def entries (x : ℕ) (k : ℕ) :=
  ((chronological P).filter (fun e => decide (P.tip e.1 = x ∧ k ≤ P.height e.1))).map
    (fun e => P.tip e.2)

theorem chron (a : Edge) : a ∈ chronological P ↔ a ∈ N.arcs ∧ a.2 ≠ P.next a.1 := by
  unfold chronological;rw [(byScore_perm ..).mem_iff,Finset.mem_toList,spare,Finset.mem_filter]

theorem serial_mem (v) : v ∈ serial P ↔ v ∈ X := by
  unfold serial;rw [(byScore_perm ..).mem_iff,Finset.mem_toList]

theorem spare_bounds (h : TreeChild X N) {u v} (m : v ∈ entries P u 0) :
    v ∈ X ∧ (serial P).idxOf u < (serial P).idxOf v := by
  obtain ⟨⟨a,b⟩,q,rfl⟩ := mem_map.mp m
  obtain ⟨k,p⟩ := mem_filter.mp q
  obtain ⟨edge,ne⟩ := (chron P _).mp k
  obtain ⟨rfl,_⟩ := of_decide_eq_true p
  have src := P.onTip a (h.arcs edge).1
  have dst := P.onTip b (h.arcs edge).2
  have e := P.starts a b edge ne
  have z := (P.rank a (h.arcs edge).1).trans_lt (P.rises a b edge)
  have sub : [P.tip a,P.tip b] <+ serial P := by
    apply index_order (Finset.mem_toList.mpr src) (Finset.mem_toList.mpr dst)
    simp [e,z]
  have n : (serial P).Nodup := (byScore_perm ..).nodup_iff.mpr (Finset.nodup_toList _)
  exact ⟨dst,ord_from_pair sub (nodup_iff_count_le_one.mp n _)⟩

theorem spare_sum (h : TreeChild X N) (v : ℕ) :
    ∑ u ∈ X, (entries P u 0).count v ≤ 2 := by
  let R := (spare P).filter fun e => P.tip e.2 = v
  have count (u) : (entries P u 0).count v = (R.filter fun e => P.tip e.1 = u).card := by
    have nd : (chronological P).Nodup := (byScore_perm ..).nodup_iff.mpr (Finset.nodup_toList _)
    have eq : (chronological P).toFinset = spare P := by
      ext e;rw [mem_toFinset,chron,spare,Finset.mem_filter]
    unfold entries
    rw [count_eq_countP,countP_map,countP_filter,countP_eq_length_filter,
      ←toFinset_card_of_nodup (nd.filter _),toFinset_filter,eq]
    congr 1
    ext e; simp [R,and_assoc]
  have eq : (∑ u ∈ X, (entries P u 0).count v) = R.card := by
    simp only [count,Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ ∈ R, 1 := by
        apply Finset.sum_congr rfl
        intro e he
        have a : e ∈ spare P := (Finset.mem_filter.mp he).1
        have r : e ∈ N.arcs := (Finset.mem_filter.mp a).1
        have m := P.onTip e.1 (h.arcs (u:=e.1) (v:=e.2) r).1
        simp [m]
      _ = R.card := by simp
  rw [eq]
  rcases R.eq_empty_or_nonempty with z|⟨a,m⟩
  · simp [z]
  have hit (e : Edge) (k : e ∈ R) : e.2 = P.top v ∧ (e.1,e.2) ∈ N.arcs := by
    obtain ⟨p,g⟩ := Finset.mem_filter.mp k
    obtain ⟨q,r⟩ := Finset.mem_filter.mp p
    exact ⟨by rw [←g];exact (P.starts _ _ q r).symm,q⟩
  have cap : (before N.arcs (P.top v)).card ≤ 2 := by
    obtain ⟨e,f⟩ := hit _ m
    rw [←e]
    have d := h.degrees (h.arcs f).2
    split_ifs at d <;> simp only [Prod.mk.injEq] at d <;> omega
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) cap
  · intro e he
    obtain ⟨z,f⟩ := hit _ he
    exact in_before.mpr (z ▸ f)
  intro i hi j hj same
  exact Prod.ext same ((hit i hi).1.trans (hit j hj).1.symm)

theorem later_entry {x n m} (h : n ≤ m) : entries P x m <+ entries P x n := by
  unfold entries
  apply Sublist.map
  induction chronological P with
  | nil => simp
  | cons e l ih =>
    simp only [filter_cons,decide_eq_true_eq]
    split_ifs
    · exact ih.cons_cons _
    · omega
    · exact ih.cons _
    exact ih

theorem side_entry {u v w} (a : (u,v) ∈ N.arcs) (b : v ≠ P.next u)
    (e : P.height u < P.height w) :
    P.tip v :: entries P (P.tip u) (P.height w) <+ entries P (P.tip u) (P.height u) := by
  have h : (chronological P).Pairwise fun i j => P.height i.1 ≤ P.height j.1 := by
    simp only [chronological,byScore,Int.ofNat_le]
    simpa using pairwise_mergeSort (le:=fun i j : Edge => decide (P.height i.1 ≤ P.height j.1))
      (by simp;exact fun _ _ _ => le_trans) (by simp;exact fun _ _ => le_total ..) (spare P).toList
  obtain ⟨l,r,eq,_⟩ := eq_append_cons_of_mem ((chron P (u,v)).mpr ⟨a,b⟩)
  rw [eq] at h
  have miss : (l.filter fun f => decide (P.tip f.1 = P.tip u ∧ P.height w ≤ P.height f.1)) = [] := by
    apply filter_eq_nil_iff.mpr
    intro f hf
    have le : P.height f.1 ≤ P.height u :=
      (pairwise_append.mp h).2.2 f hf _ (mem_cons_self ..)
    simp;omega
  have sub :
      r.filter (fun f => decide (P.tip f.1 = P.tip u ∧ P.height w ≤ P.height f.1)) <+
      r.filter (fun f => decide (P.tip f.1 = P.tip u ∧ P.height u ≤ P.height f.1)) := by
    clear h eq
    induction r with
    | nil => simp
    | cons i r ih =>
      simp only [filter_cons,decide_eq_true_eq]
      split_ifs
      · exact ih.cons_cons _
      · omega
      · exact ih.cons _
      exact ih
  unfold entries
  simp only [eq,filter_append,miss,nil_append,filter_cons,decide_eq_true_eq,
    true_and,eq_self,e.not_ge,le_refl,ite_true,ite_false,map_append,map_cons]
  exact ((sub.map _).cons_cons _).trans (sublist_append_right ..)

end CherryDeficit
