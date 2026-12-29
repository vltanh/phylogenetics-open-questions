module

public import TripletMax.CutPrice

@[expose] public section

namespace TripletMax

open Finset
variable {t : Tree} {A B D X V : Clade} {E : Edges}

theorem spine_on (g : GraphOn V E) (sub : A ⊆ V) (t : Tree) (ht : On A t)
    (xs : List ℕ) (fresh : Disjoint V xs.toFinset) (unique : xs.Nodup) :
    On (A ∪ xs.toFinset) (spine t xs) ∧
    price (cut E) (spine t xs) = price (cut E) t + xs.length * cut E A := by
  induction xs with
  | nil => simp [spine,ht]
  | cons x xs ih =>
    obtain ⟨nx,ux⟩ := List.nodup_cons.mp unique
    have nxv : x ∉ V := fun xv => disjoint_left.mp fresh xv (by simp)
    have dx : Disjoint V xs.toFinset := by
      apply disjoint_left.mpr
      exact fun y hy k => disjoint_left.mp fresh hy (by simp [List.mem_toFinset.mp k])
    obtain ⟨hs,hc⟩ := ih dx ux
    have nxa : x ∉ A := fun h => nxv (sub h)
    have ds : Disjoint (A ∪ xs.toFinset) {x} := by simp [nxa,nx]
    have eq : (A ∪ xs.toFinset) ∪ {x} = A ∪ (x :: xs).toFinset := by
      ext y
      simp
    have cutEq : cut E (A ∪ (x :: xs).toFinset) = cut E A := by
      rw [← cut_inter g, union_inter_distrib_right, inter_eq_left.mpr sub,
        Finset.disjoint_iff_inter_eq_empty.mp fresh.symm, union_empty]
    refine ⟨eq ▸ fork_on hs (singleton_on x) ds, ?_⟩
    rw [spine,price,hc,hs.2,leaves,eq,cutEq,List.length_cons,Nat.add_mul,Nat.one_mul,
      price]
    omega

theorem lower_cut (g : GraphOn V E) (fresh : Disjoint V D)
    (b k : ℕ) (pos : 0 < k) (yes : CutAtLeast V E k) :
    ∃ t, On (V ∪ D) t ∧ D.card * k ≤ utility 1 b t (pairs E) := by
  obtain ⟨A,sub,h⟩ := yes
  have a : A.Nonempty := by
    by_contra z
    rw [not_nonempty_iff_eq_empty.mp z, cut_empty] at h
    omega
  have prop : A ⊂ V := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    intro eq
    rw [eq,cut_full g] at h
    omega
  obtain ⟨l,hl⟩ := species_exists A a
  obtain ⟨r,hr⟩ := species_exists (V \ A) (sdiff_nonempty.mpr prop.2)
  obtain ⟨hs,hc⟩ := spine_on g sub l hl D.toList
    (by simpa using fresh) (nodup_toList D)
  rw [toList_toFinset] at hs
  rw [length_toList] at hc
  have d : Disjoint (A ∪ D) (V \ A) :=
    disjoint_union_left.mpr ⟨disjoint_sdiff, fresh.symm.mono_right sdiff_subset⟩
  have base := fork_on hs hr d
  rw [union_right_comm,union_comm A,sdiff_union_of_subset sub] at base
  refine ⟨_,base,?_⟩
  have ml : V ⊆ leaves (.fork (spine l D.toList) r) := base.2.symm ▸ subset_union_left
  rw [cut_identity b base.1 (graph_mono g ml),price,hc]
  have := Nat.mul_le_mul_left D.card h
  omega

theorem spacer_sizes (V : Clade) (E : Edges) :
    Disjoint V (spacers V E) ∧ (spacers V E).card = width V E := by
  unfold spacers
  constructor
  · apply disjoint_left.mpr
    intro x hx m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have le := le_sup (f := id) hx
    simp only [id_eq] at le
    omega
  · rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),card_range]

theorem cut_decision (g : GraphOn V E) (b k : ℕ) (pos : 0 < k) (cap : k ≤ E.length) :
    (∃ t, On (host V E) t ∧ width V E * k ≤ utility 1 b t (pairs E)) ↔
    CutAtLeast V E k := by
  obtain ⟨d,sz⟩ := spacer_sizes V E
  unfold host
  rw [← sz]
  constructor
  · rintro ⟨t,ht,h⟩
    by_contra no
    exact (not_lt_of_ge h) (upper_cut g _ sz.ge b k pos cap no t ht)
  · exact lower_cut g d b k pos

theorem pairs_cover (g : GraphOn V E) : covers V (pairs E) := by
  intro t h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  exact union_subset (singleton_subset_iff.mpr (g e he).1)
    (singleton_subset_iff.mpr (g e he).2.1)

theorem species_subset (P : Family) (X : Clade) :
    species P ⊆ X ↔ covers X P := by
  induction P with
  | nil => simp [species,covers]
  | cons t P ih =>
    change leaves t ∪ species P ⊆ X ↔ _
    rw [union_subset_iff,ih]
    simp [covers]

/-- `thm:pairs` The singleton genes realize the full host label set. -/
theorem input_union (g : GraphOn V E) :
    species (withTaxa (host V E) E) = host V E := by
  have all (P : Family) (L : List ℕ) :
      species (P ++ L.map Tree.leaf) = species P ∪ L.toFinset := by
    induction P with
    | nil =>
      change species ([] ++ L.map Tree.leaf) = ∅ ∪ L.toFinset
      rw [empty_union,List.nil_append]
      induction L with
      | nil => rfl
      | cons x xs ii =>
        change ({x} : Clade) ∪ species (xs.map Tree.leaf) = _
        simp [ii]
    | cons g P ih =>
      change leaves g ∪ species (P ++ L.map Tree.leaf) = (leaves g ∪ species P) ∪ _
      rw [ih,union_assoc]
  have sub := (species_subset _ _).mpr (pairs_cover (graph_mono g
    (show V ⊆ host V E from subset_union_left)))
  rw [withTaxa,all,sort_toFinset,union_eq_right.mpr sub]

theorem add_tips (a b : ℕ) (t : Tree) (X : Clade) (E : Edges) :
    utility a b t (withTaxa X E) = utility a b t (pairs E) := by
  have nils (L : List ℕ) : ((L.map Tree.leaf).map (linear a b t)).sum = 0 := by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih]
      simp [linear,coalescence,duplications]
  rw [utility,withTaxa,List.map_append,List.sum_append,nils,add_zero]
  rfl

/-- `thm:pairs` Unpruned threshold equivalence for pairs and singleton genes. -/
theorem cut_threshold (g : GraphOn V E) (c : Goal) (hc : MainCost c)
    (k : ℕ) (pos : 0 < k) (cap : k ≤ E.length) :
    let P := withTaxa (host V E) E
    (∃ t, On (species P) t ∧ width V E * k ≤ total c t P + debit c P) ↔
      CutAtLeast V E k := by
  have left : dcWeight c = 1 := by rcases hc with rfl|rfl|rfl <;> rfl
  have no : c ≠ .RF := by rcases hc with rfl|rfl|rfl <;> decide
  dsimp only
  rw [← cut_decision g (dupWeight c) k pos cap, input_union g]
  apply exists_congr
  intro t
  apply and_congr_right
  intro h
  rw [reconciliation_identity _ _ _ h.1 no, left, add_tips]

end TripletMax
