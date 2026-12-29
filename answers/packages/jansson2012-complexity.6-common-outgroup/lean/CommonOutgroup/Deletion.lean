module

public import CommonOutgroup.Size

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V C : Type*} [Fintype V] [Fintype C] {G : Graph V C}
    {S : Finset (Option V)} {D : Finset C} {j : C}

theorem deletion_iff (G : Graph V C) (D : Finset C) :
    Disconnects G D ↔ ∃ S, Separates G S ∧ colors G S ⊆ D := by
  classical
  let R (u v : Option V) := ∃ j ∉ D, G.edge j u v
  let S := univ.filter (Relation.ReflTransGen R none)
  constructor
  · intro hd
    refine ⟨S,⟨mem_filter.mpr ⟨mem_univ _,.refl⟩,fun h => hd (mem_filter.mp h).2⟩,?_⟩
    intro j hj
    obtain ⟨u,hu,v,hv,he⟩ := mem_colors.mp hj
    by_contra h
    exact hv (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.tail ⟨j,h,he⟩⟩)
  · rintro ⟨U,hU,hsub⟩ h
    have stay (x : Option V) (hx : Relation.ReflTransGen R none x) : x ∈ U := by
      induction hx with
      | refl => exact hU.1
      | tail _ h' ih =>
        obtain ⟨j,hj,he⟩ := h'
        by_contra hnot
        exact hj (hsub (mem_colors.mpr ⟨_,ih,_,hnot,he⟩))
    exact hU.2 (stay _ h)

theorem budget_iff (G : Graph V C) (k : ℕ) :
    (∃ D, Disconnects G D ∧ D.card ≤ k) ↔ (∃ S, Separates G S ∧ cost G S ≤ k) := by
  constructor
  · rintro ⟨D,hd,hk⟩
    obtain ⟨U,hu,hsub⟩ := (deletion_iff G D).mp hd
    exact ⟨U,hu,(card_le_card hsub).trans hk⟩
  · rintro ⟨U,hu,hk⟩
    exact ⟨colors G U,(deletion_iff G _).mpr ⟨U,hu,Subset.refl _⟩,hk⟩

theorem mem_mandatory :
    j ∈ mandatory G ↔ ∀ S, Separates G S → j ∈ colors G S := by
  simp [mandatory]

theorem mandatory_test [DecidableEq C] (G : Graph V C) (j : C) :
    j ∈ mandatory G ↔ ¬ Disconnects G (univ.erase j) := by
  rw [deletion_iff,mem_mandatory]
  constructor
  · rintro h ⟨U,hu,hs⟩
    exact notMem_erase j _ (hs (h U hu))
  · intro h U hu
    by_contra hn
    exact h ⟨U,hu,fun _ h' => mem_erase.mpr
      ⟨by rintro rfl; contradiction,mem_univ _⟩⟩

theorem residual_colors :
    j ∈ colors (residual G) S ↔ j ∈ colors G S ∧ j ∉ mandatory G := by
  rw [mem_colors,mem_colors]
  constructor
  · rintro ⟨u,hu,v,hv,hj,he⟩
    exact ⟨⟨u,hu,v,hv,he⟩,hj⟩
  · rintro ⟨⟨u,hu,v,hv,he⟩,hj⟩
    exact ⟨u,hu,v,hv,hj,he⟩

theorem residual_avoidable (G : Graph V C) : Avoidable (residual G) := by
  classical
  intro j
  by_cases h : j ∈ mandatory G
  · exact ⟨{none},⟨mem_singleton_self _,by simp⟩,fun f => (residual_colors.mp f).2 h⟩
  have h' := mt mem_mandatory.mpr h
  push Not at h'
  obtain ⟨U,hu,hj⟩ := h'
  exact ⟨U,hu,fun f => hj (residual_colors.mp f).1⟩

theorem residual_cost (hs : Separates G S) :
    cost (residual G) S + (mandatory G).card = cost G S := by
  classical
  have hsub : mandatory G ⊆ colors G S := fun _ h => mem_mandatory.mp h S hs
  have he : colors (residual G) S = colors G S \ mandatory G := by
    ext j
    rw [residual_colors,mem_sdiff]
  rw [cost,cost,he,card_sdiff_add_card_eq_card hsub]

theorem residual_transfer {T : Finset (Option V)} (hs : Separates G S)
    (ht : Separates G T) {m d : ℕ} (hmd : d ≤ m)
    (h : d * cost (residual G) S ≤ m * cost (residual G) T) :
    d * cost G S ≤ m * cost G T := by
  rw [← residual_cost hs,← residual_cost ht,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ hmd)

end

end CommonOutgroup
