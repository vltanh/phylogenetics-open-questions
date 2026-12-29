module

public import TripletMax.Branches

@[expose] public section

namespace TripletMax

open Finset
variable {t g : Tree} {A B X V : Clade} {e : ℕ × ℕ} {z : ℕ}
variable {E : Edges}

theorem top_cut (ht : On X t) (e : ℕ × ℕ) (u : e.1 ∈ X) (v : e.2 ∈ X)
    (ne : e.1 ≠ e.2) : topPair t e = crosses e (topSide t) := by
  rw [← ht.2] at u v
  cases t with
  | leaf x =>
    simp only [leaves,mem_singleton] at u v
    exact False.elim (ne (u.trans v.symm))
  | fork l r =>
    have side (i : ℕ) (h : i ∈ leaves (.fork l r)) :
        i ∈ leaves r ↔ i ∉ leaves l :=
      ⟨fun k j => disjoint_left.mp ht.1.2.2 j k, (mem_union.mp h).resolve_left⟩
    by_cases a : e.1 ∈ leaves l <;> by_cases b : e.2 ∈ leaves l <;>
      simp [topPair,topSide,crosses,lca,insert_subset_iff,side _ u,side _ v,a,b]

theorem realize_side (sub : A ⊂ X) (ha : A.Nonempty) :
    ∃ t, On X t ∧ topSide t = A := by
  obtain ⟨l,hl⟩ := species_exists A ha
  obtain ⟨r,hr⟩ := species_exists (X \ A) (sdiff_nonempty.mpr sub.2)
  have k := fork_on hl hr disjoint_sdiff
  rw [union_comm,sdiff_union_of_subset sub.1] at k
  exact ⟨_,k,hl.2⟩

theorem anchor_free (V : Clade) (e : ℕ × ℕ) : anchor V e ∉ V := by
  intro h
  have v := le_sup (f := id) h
  change V.sup id + 1 + Nat.pair e.1 e.2 ≤ V.sup id at v
  omega

theorem anchor_eq (V : Clade) {i j : ℕ × ℕ} : anchor V i = anchor V j ↔ i = j := by
  simp [anchor,Nat.pair_eq_pair,Prod.ext_iff]

theorem extend_subset (h : A ⊆ V) (E : Edges) : extended V A E ⊆ universeOf V E := by
  apply union_subset_union h
  intro x hx
  obtain ⟨e,k,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,(List.mem_filter.mp k).1,rfl⟩)

theorem extend_vertex (A : Clade) (E : Edges) {x : ℕ} (hx : x ∈ V) :
    x ∈ extended V A E ↔ x ∈ A := by
  constructor
  · intro h
    rcases mem_union.mp h with k|k
    · exact k
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp k)
    exact False.elim (anchor_free _ _ hx)
  · exact mem_union_left _

theorem extend_anchor_side (h : A ⊆ V) (he : e ∈ E) :
    anchor V e ∈ extended V A E ↔ e.1 ∉ A := by
  simp [extended,show anchor V e ∉ A from fun k => anchor_free _ _ (h k),anchor_eq,he]

theorem private_tag (g : GraphOn V E) (he : e ∈ E) :
    Tagged (universeOf V E) e (anchor V e) := by
  obtain ⟨u,v,d⟩ := g e he
  exact ⟨mem_union_left _ u,mem_union_left _ v,d,
    mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem he)),
    fun h => anchor_free _ _ (h ▸ u), fun h => anchor_free _ _ (h ▸ v)⟩

theorem dup_profile (g : GraphOn V E) :
    ∀ t ∈ dupInput V E, On (universeOf V E) t := by
  intro t h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  exact branch_on (private_tag g he)

theorem extend_nontrivial (g : GraphOn V E) (non : E ≠ []) (h : A ⊆ V) :
    (extended V A E).Nonempty ∧ extended V A E ⊂ universeOf V E := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil E non
  have a := extend_vertex A E (g i hi).1
  have b := extend_anchor_side h hi
  obtain ⟨u,_,_,z,_⟩ := private_tag g hi
  refine ⟨?_, extend_subset h _, ?_⟩
  · by_cases k : i.1 ∈ A
    · exact ⟨_, a.mpr k⟩
    · exact ⟨_, b.mpr k⟩
  · intro k
    exact (b.mp (k z)) (a.mp (k u))

theorem private_spans (g : GraphOn V E) (ht : On (universeOf V E) t)
    (a : A ⊆ V) (side : topSide t = extended V A E) (he : e ∈ E) :
    lca t (leaves (wedge e (anchor V e))) = [] := by
  obtain ⟨u,_,_,k,n,_⟩ := private_tag g he
  have x := top_cut ht (e.1,anchor V e) u k n
  rw [side] at x
  have top : topPair t (e.1,anchor V e) = 1 := by
    rw [x]
    by_cases d : e.1 ∈ A <;>
      simp [crosses, extend_anchor_side a he,extend_vertex A E (g _ he).1,d]
  unfold topPair at top
  split at top
  · rename_i b
    exact root_mono ht.1 (by simp)
      (by simp [wedge,leaves,pair_leaves,insert_subset_iff]) b
  · contradiction

theorem dup_control (ht : On X t) (E : Edges) (f : ℕ × ℕ → ℕ)
    (tags : ∀ e ∈ E, Tagged X e (f e)) :
    let score := total .D t (E.map fun e => branchGene X e (f e))
    let target := E.length * (X.card - 3) + cut E (topSide t)
    score ≤ target ∧
    ((∀ e ∈ E, lca t (leaves (wedge e (f e))) = []) → score = target) := by
  dsimp only
  induction E with
  | nil => simp [cut,total]
  | cons e E ih =>
    obtain ⟨bound,exactly⟩ := ih (fun y hy => tags y (by simp [hy]))
    have tag := tags e (by simp)
    have c := top_cut ht e tag.1 tag.2.1 tag.2.2.1
    have h := (branch_bound tag ht).1
    rw [c] at h
    have dup (g : Tree) : eventCost .D t g = duplications t g := by
      simp [eventCost,linear,dcWeight,dupWeight,offset]
    change eventCost .D t (branchGene X e (f e)) +
      total .D t (E.map fun e => branchGene X e (f e)) ≤
        (E.length+1) * (X.card-3) + (crosses e (topSide t) + cut E (topSide t)) ∧
      (_ → eventCost .D t (branchGene X e (f e)) +
        total .D t (E.map fun e => branchGene X e (f e)) =
        (E.length+1) * (X.card-3) + (crosses e (topSide t) + cut E (topSide t)))
    rw [dup,Nat.add_mul,Nat.one_mul]
    refine ⟨by omega,fun roots => ?_⟩
    rw [(branch_equal tag ht (roots _ (by simp))).1,c,
      exactly (fun y hy => roots _ (by simp [hy]))]
    omega

/-- `thm:dup` Exact cut threshold on complete duplication profiles. -/
theorem complete_dup_decision (V : Clade) (E : Edges) (g : GraphOn V E)
    (non : E ≠ []) (k : ℕ) :
    (∃ t, On (universeOf V E) t ∧
      E.length * ((universeOf V E).card - 3) + k ≤ total .D t (dupInput V E)) ↔
      CutAtLeast V E k := by
  constructor
  · rintro ⟨t,ht,score⟩
    have bound := (dup_control ht E (anchor V) (fun _ he => private_tag g he)).1
    refine ⟨topSide t ∩ V,inter_subset_right,?_⟩
    rw [cut_inter g]
    unfold dupInput at score
    omega
  · rintro ⟨A,a,score⟩
    obtain ⟨n,s⟩ := extend_nontrivial g non a
    obtain ⟨t,ht,k⟩ := realize_side s n
    refine ⟨t,ht,?_⟩
    have eq := (dup_control ht E (anchor V) (fun _ he => private_tag g he)).2
      (fun _ he => private_spans g ht a k he)
    have same : extended V A E ∩ V = A := by
      ext x
      exact ⟨fun h => (extend_vertex _ _ (mem_inter.mp h).2).mp (mem_inter.mp h).1,
        fun h => mem_inter.mpr ⟨mem_union_left _ h,a h⟩⟩
    rw [dupInput,eq,k,← cut_inter g,same]
    exact Nat.add_le_add_left score _

end TripletMax
