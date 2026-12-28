module

public import CoupledClusters.Paths
public import CoupledClusters.Width

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

lemma width_forest (d : V → ℕ) (S : Finset V) (A : Finset Arc)
    (vertices : ∀ e ∈ A, e.1 ∈ S ∧ e.2 ∈ S)
    (order : ∀ e ∈ A, d e.1 < d e.2)
    (thin : ∀ v, (pre A v).card ≤ 1) : WidthAtMost S A 1 := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|pos
    · have empty : A = ∅ := eq_empty_iff_forall_notMem.mpr fun _ he =>
        notMem_empty _ (vertices _ he).1
      subst A
      refine ⟨⟨1,fun _ => ∅,fun _ => 0⟩,by decide,?_,?_,?_,?_,?_⟩ <;> simp
    obtain ⟨v,hv,top⟩ := exists_max_image S d pos
    let E := A.filter fun e => e.2 ≠ v
    have prior {u} (h : (u,v) ∈ A) : u ∈ S.erase v := by
      have ord : d u < d v := order _ h
      exact mem_erase.mpr ⟨fun he => (ne_of_lt ord) (congrArg d he),(vertices _ h).1⟩
    have ok : ∀ e ∈ E, e.1 ∈ S.erase v ∧ e.2 ∈ S.erase v := by
      intro e he
      obtain ⟨h,m⟩ := mem_filter.mp he
      obtain ⟨a,b⟩ := vertices e h
      have lt := (order e h).trans_le (top _ b)
      exact ⟨mem_erase.mpr ⟨fun he => (ne_of_lt lt) (congrArg d he),a⟩,mem_erase.mpr ⟨m,b⟩⟩
    obtain ⟨B,count,ord,bags,verts,arcs,ri⟩ := ih (S.erase v) (erase_ssubset hv) E ok
      (fun _ h => order _ (mem_filter.mp h).1)
      (fun u => (card_le_card (pre_subset (filter_subset _ _) u)).trans (thin u))
    obtain ⟨p,hp⟩ : ∃ p, pre A v ⊆ B.bag p ∧ p < B.count := by
      rcases (pre A v).eq_empty_or_nonempty with e|⟨u,hu⟩
      · exact ⟨0,by simp [e],count⟩
      obtain ⟨i,hi,h⟩ := verts u (prior (mem_pre.mp hu))
      exact ⟨i,fun a ha => (card_le_one_iff.mp (thin v) hu ha) ▸ h,hi⟩
    let D := insert v (pre A v)
    let T := fun i => if i = B.count then D else B.bag i
    let f := fun i => if i = B.count then p else B.parent i
    have before {i} (hi : i < B.count) : T i = B.bag i := by simp [T,ne_of_lt hi]
    have last : T B.count = D := by simp [T]
    refine ⟨⟨B.count+1,T,f⟩,Nat.succ_pos _,?_,?_,?_,?_,?_⟩
    · intro i hi hpos
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · simpa [f,ne_of_lt lt] using ord i lt hpos
      · simpa [f] using hp.2
    · intro i hi
      change T i ⊆ S ∧ (T i).card ≤ 2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · rw [before lt]
        exact ⟨(bags i lt).1.trans (erase_subset _ _),(bags i lt).2⟩
      rw [last]
      exact ⟨insert_subset hv (fun _ h => (vertices _ (mem_pre.mp h)).1),
        (card_insert_le _ _).trans (Nat.add_le_add_right (thin v) 1)⟩
    · intro u hu
      by_cases e : u = v
      · exact ⟨B.count,Nat.lt_succ_self _,by change u ∈ T _; rw [last,e]; exact mem_insert_self _ _⟩
      obtain ⟨i,hi,m⟩ := verts u (mem_erase.mpr ⟨e,hu⟩)
      exact ⟨i,Nat.lt_succ_of_lt hi,by change u ∈ T _; rw [before hi]; exact m⟩
    · rintro ⟨a,b⟩ he
      by_cases e : b = v
      · subst b
        refine ⟨B.count,Nat.lt_succ_self _,?_⟩
        change a ∈ T _ ∧ v ∈ T _
        rw [last]
        exact ⟨mem_insert_of_mem (mem_pre.mpr he),mem_insert_self _ _⟩
      obtain ⟨i,hi,m⟩ := arcs (a,b) (mem_filter.mpr ⟨he,e⟩)
      refine ⟨i,Nat.lt_succ_of_lt hi,?_⟩
      change a ∈ T _ ∧ b ∈ T _
      rw [before hi]
      exact m
    · intro i hi j hj
      change T i ∩ T j ⊆ T (f i)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
      · rw [before lt,before (lt_trans hj lt),show f i = B.parent i by simp [f,ne_of_lt lt],
          before ((ord i lt (Nat.zero_lt_of_lt hj)).trans lt)]
        exact ri i lt j hj
      rw [last,before hj,show f B.count = p by simp [f],before hp.2]
      intro u hu
      obtain ⟨a,b⟩ := mem_inter.mp hu
      exact hp.1 ((mem_insert.mp a).resolve_left (mem_erase.mp ((bags _ hj).1 b)).1)

lemma width_le {U : Finset V} {E : Finset Arc} {w k : ℕ} (h : WidthAtMost U E w)
    (le : w ≤ k) : WidthAtMost U E k := by
  obtain ⟨B,a,b,c,d⟩ := h
  exact ⟨B,a,b,fun i hi => ⟨(c i hi).1,(c i hi).2.trans (Nat.add_le_add_right le _)⟩,d⟩

/-- `lem:forest` The network has treewidth at most its rank plus one. -/
theorem Proof.network_width {N : Graph} {X : Finset ℕ} (n : net N X) :
    WidthAtMost N.vertices N.arcs (rank N + 1) := by
  let R := N.vertices.filter (fun v => (pre N.arcs v).card = 2)
  let E := N.arcs.filter fun e => e.2 ∉ R
  let F := (N.arcs.filter fun e => e.2 ∈ R).image Prod.swap
  obtain ⟨d,hd⟩ := n.2.2.2.2.1
  have thin : ∀ v, (pre E v).card ≤ 1 := by
    intro v
    rcases (pre E v).eq_empty_or_nonempty with e|⟨u,hu⟩
    · simp [e]
    obtain ⟨he,hr⟩ := mem_filter.mp (mem_pre.mp hu)
    have hv : v ∈ N.vertices := (arc_vertices n he).2
    have le := card_le_card (pre_subset (show E ⊆ N.arcs from filter_subset _ _) v)
    by_cases h : v = N.root
    · subst v
      rw [root_pre_zero n] at le
      exact le.trans (Nat.zero_le _)
    rcases nonroot_pre_count n hv h with c|c
    · exact le.trans c.le
    exact (hr (mem_filter.mpr ⟨hv,c⟩)).elim
  have forest := width_forest d N.vertices E (fun _ h => arc_vertices n (mem_filter.mp h).1)
    (fun _ h => hd _ (mem_filter.mp h).1) thin
  have ends : ∀ e ∈ F, e.1 ∈ R ∧ e.2 ∈ N.vertices := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨(mem_filter.mp ha).2,(arc_vertices n (mem_filter.mp ha).1).1⟩
  have dec := Proof.width_add_requirements forest ends
  rw [union_eq_left.mpr (show R ⊆ N.vertices from filter_subset _ _), Nat.add_comm,
    ← Proof.rank_eq_indegree_two n] at dec
  obtain ⟨B,pos,ord,bags,verts,edges,ri⟩ := dec
  refine ⟨B,pos,ord,bags,verts,?_,ri⟩
  intro e he
  by_cases m : e.2 ∈ R
  · obtain ⟨i,hi,x,y⟩ := edges e.swap (mem_union_right _
      (mem_image_of_mem _ (mem_filter.mpr ⟨he,m⟩)))
    exact ⟨i,hi,y,x⟩
  exact edges e (mem_union_left _ (mem_filter.mpr ⟨he,m⟩))

end
end CoupledClustersChallenge
