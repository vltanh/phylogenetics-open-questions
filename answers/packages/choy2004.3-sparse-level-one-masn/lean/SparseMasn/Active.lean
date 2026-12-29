module

public import SparseMasn.Residues

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


variable {S B : Finset (Fin v)}

theorem Active.up (p : N.Active S y) (e : N.Below x y) : N.Active S x := by
  obtain ⟨z,w,t⟩ := p
  exact ⟨z,w,e.trans t⟩

theorem binary_active (k : x ∈ N.binary S) : N.Active S x := by
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < #(N.exits S x) by rw [(mem_filter.mp k).2];decide)
  obtain ⟨e,t⟩ := (mem_filter.mp m).2
  exact t.up (.edge e)

theorem core_active (k : x ∈ N.core S) : N.Active S x := by
  rcases mem_union.mp k with e|e
  · exact ⟨_,e,.refl _⟩
  · exact binary_active (mem_sdiff.mp e).1

theorem core_subset : N.core S ⊆ N.marks S := subset_union_left

theorem seed_subset : S ⊆ N.marks S := subset_trans subset_union_left core_subset

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d

theorem owner_gall (hh : N.Hybrid h) : ∃ l m, N.Gall (N.owner h) h l m := by
  unfold owner
  rw [dite_eq_left (gall_at d hh)]
  exact (gall_at d hh).choose_spec

theorem owner_regime (hh : N.Hybrid h) (ha : N.Active S h) : N.owner h ∈ N.binary S := by
  obtain ⟨l,m,p⟩ := owner_gall d hh
  have e := first_edge p.left
  have f := first_edge p.right
  have k := p.head_ne d
  apply mem_filter.mpr
  refine ⟨mem_univ _,card_eq_two.mpr ⟨_,_,k,?_⟩⟩
  ext i
  simp only [exits,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  exact ⟨fun t => p.children d t.1,by
    rintro (rfl|rfl)
    · exact ⟨e.1,ha.up e.2.1⟩
    · exact ⟨f.1,ha.up f.2.1⟩⟩

theorem active_split (a₁ : N.Edge x a) (a₂ : N.Active S a)
    (b₁ : N.Edge x b) (b₂ : N.Active S b) (ne : a ≠ b) : x ∈ N.binary S := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,card_eq_two.mpr ⟨_,_,ne,?_⟩⟩
  ext i
  simp only [exits,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨e,_⟩
    rcases children_eq d a₁ b₁ ne with t|t <;> simp [Edge,t] at e <;> tauto
  · rintro (rfl|rfl)
    · exact ⟨a₁,a₂⟩
    · exact ⟨b₁,b₂⟩

theorem binary_cost (S : Finset (Fin v)) :
    #(N.binary S) ≤ #(N.activeHybrids S) + #S := by
  let F := fun x y => N.Edge x y ∧ N.Active S y
  let A := univ.filter (N.Active S)
  have t : ∑ x, #(N.exits S x) = ∑ y, #(univ.filter (fun x => F x y)) :=
    (incidence F).symm
  have out : #A + #(N.binary S) ≤ (∑ x, #(N.exits S x)) + #S := by
    have cs : #S = ∑ x, if x ∈ S then 1 else 0 := by
      rw [← card_filter];simp
    unfold A binary
    rw [cs,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases a : N.Active S x
    · by_cases m : x ∈ S
      · simp only [ite_eq_left a,ite_eq_left m];split <;> omega
      obtain ⟨y,hy,w⟩ := a
      obtain rfl | ⟨z,e,t⟩ := w.first
      · contradiction
      have c : 0 < #(N.exits S x) := card_pos.mpr ⟨z,mem_filter.mpr
        ⟨mem_univ _,e,y,hy,t⟩⟩
      simp only [ite_eq_left (show N.Active S x from ⟨y,hy,w⟩)]
      split_ifs <;> omega
    · split_ifs <;> omega
  have inp : ∑ y, #(univ.filter (fun x => F x y)) ≤ #A + #(N.activeHybrids S) := by
    unfold A activeHybrids
    rw [card_filter,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases a : N.Active S y
    · have eq : univ.filter (fun x => F x y) = N.parents y := by
        ext; simp [F,a]
      rw [eq]
      have t := parents_le d y
      simp [a,Hybrid]
      split <;> omega
    · simp [F,a]
  omega

include lev

theorem owner_unique (p : N.Hybrid h) (q : N.Hybrid g) (eq : N.owner h = N.owner g) :
    h = g := by
  obtain ⟨_,_,t⟩ := owner_gall d p
  obtain ⟨_,_,u⟩ := owner_gall d q
  exact t.unique d lev u (.inl rfl) (.inl eq)

theorem surplus_cost (S : Finset (Fin v)) : #(N.surplus S) ≤ #S := by
  have su : (N.activeHybrids S).image N.owner ⊆ N.binary S := by
    intro x hx
    obtain ⟨h,r,rfl⟩ := mem_image.mp hx
    exact owner_regime d (mem_filter.mp r).2.2 (mem_filter.mp r).2.1
  have inj : Set.InjOn N.owner ↑(N.activeHybrids S) :=
    fun _ p _ q => owner_unique d lev (mem_filter.mp p).2.2 (mem_filter.mp q).2.2
  unfold surplus
  rw [card_sdiff_of_subset su,card_image_of_injOn inj]
  have t := binary_cost d S
  omega

theorem marks_cost (S : Finset (Fin v)) : #(N.marks S) ≤ 4 * #S := by
  have one : ∀ x, #(N.owners S x) ≤ 1 := fun _ =>
    le_trans card_image_le (card_le_one.mpr (fun _ p _ q =>
      ArmTarget.unique d lev (mem_filter.mp p).2.2 (mem_filter.mp q).2.2))
  have first : #(N.core S) ≤ 2 * #S := by
    unfold core
    have c := card_union_le S (N.surplus S)
    have t := surplus_cost d lev S
    omega
  unfold marks
  have second : #((N.core S).biUnion (N.owners S)) ≤ #(N.core S) :=
    le_trans card_biUnion_le (le_trans (sum_le_sum (fun x _ => one x)) (by simp))
  have t := card_union_le (N.core S) ((N.core S).biUnion (N.owners S))
  omega

omit lev in
theorem mark_active (e : x ∈ N.marks S) : N.Active S x := by
  rcases mem_union.mp e with k|k
  · exact core_active k
  obtain ⟨a,ca,j⟩ := mem_biUnion.mp k
  obtain ⟨h,m,rfl⟩ := mem_image.mp j
  obtain ⟨ha,t⟩ := (mem_filter.mp m).2
  obtain ⟨_,_,p⟩ := owner_gall d t.1
  exact ha.up p.reaches

end Network

end SparseMasn
