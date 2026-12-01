import DenseQnet.Main

set_option autoImplicit false

namespace DenseQnet

/-- Endpoint update on actual port labels, using only the coordinate betweenness answer. -/
noncomputable def portEndpointStep (pos : ℕ → ℕ) (left right x : ℕ) : ℕ × ℕ := by
  classical
  exact if between (pos right) (pos left) (pos x) then (x, right)
    else if between (pos left) (pos right) (pos x) then (left, x)
    else (left, right)

noncomputable def portEndpointFold (pos : ℕ → ℕ) (left right : ℕ) (xs : List ℕ) : ℕ × ℕ :=
  xs.foldl (fun p x => portEndpointStep pos p.1 p.2 x) (left, right)

noncomputable def recoveredEndpoint (U : Finset ℕ) (pos : ℕ → ℕ) (left right : ℕ) : ℕ :=
  (portEndpointFold pos left right U.toList).1

noncomputable def portRank (U : Finset ℕ) (pos : ℕ → ℕ) (e a : ℕ) : ℕ := by
  classical
  exact if a = e then 0 else 1 + (U.filter (fun b => between (pos e) (pos b) (pos a))).card

def portNaturalRank (U : Finset ℕ) (pos : ℕ → ℕ) (a : ℕ) : ℕ :=
  (U.filter (fun b => pos b < pos a)).card

/-- Relabelling an update commutes with the concrete endpoint algorithm. -/
theorem endpoint_step_coordinates (pos : ℕ → ℕ) (left right x : ℕ) :
    let p := portEndpointStep pos left right x
    (pos p.1, pos p.2) = endpointStep (pos left) (pos right) (pos x) := by
  unfold portEndpointStep endpointStep
  split_ifs <;> rfl

/-- Relabelling the whole scan commutes, without an order promise. -/
theorem endpoint_fold_coordinates (pos : ℕ → ℕ) (left right : ℕ) (xs : List ℕ) :
    let p := portEndpointFold pos left right xs
    (pos p.1, pos p.2) = endpointFold (pos left) (pos right) (xs.map pos) := by
  induction xs generalizing left right with
  | nil => rfl
  | cons x xs ih =>
      let q := portEndpointStep pos left right x
      have hq : (pos q.1, pos q.2) = endpointStep (pos left) (pos right) (pos x) :=
        endpoint_step_coordinates pos left right x
      change (pos (portEndpointFold pos q.1 q.2 xs).1,
          pos (portEndpointFold pos q.1 q.2 xs).2) =
        endpointFold (endpointStep (pos left) (pos right) (pos x)).1
          (endpointStep (pos left) (pos right) (pos x)).2 (xs.map pos)
      rw [← hq]
      exact ih q.1 q.2

lemma endpoint_step_members (U : Finset ℕ) (pos : ℕ → ℕ) (left right x : ℕ)
    (hl : left ∈ U) (hr : right ∈ U) (hx : x ∈ U) :
    (portEndpointStep pos left right x).1 ∈ U ∧
      (portEndpointStep pos left right x).2 ∈ U := by
  unfold portEndpointStep
  split_ifs <;> simp_all

lemma endpoint_fold_members (U : Finset ℕ) (pos : ℕ → ℕ) (left right : ℕ)
    (xs : List ℕ) (hl : left ∈ U) (hr : right ∈ U)
    (hxs : ∀ x ∈ xs, x ∈ U) :
    (portEndpointFold pos left right xs).1 ∈ U ∧
      (portEndpointFold pos left right xs).2 ∈ U := by
  induction xs generalizing left right with
  | nil => exact ⟨hl, hr⟩
  | cons x xs ih =>
      have hmem := endpoint_step_members U pos left right x hl hr (hxs x (by simp))
      exact ih (portEndpointStep pos left right x).1
        (portEndpointStep pos left right x).2 hmem.1 hmem.2
        (fun y hy => hxs y (by simp [hy]))

/-- The actual recovered label belongs to U and has least coordinate. -/
theorem recovered_endpoint_spec (U : Finset ℕ) (pos : ℕ → ℕ) (left right : ℕ)
    (hl : left ∈ U) (hr : right ∈ U) (hlr : pos left < pos right) :
    recoveredEndpoint U pos left right ∈ U ∧
      ∀ x ∈ U, pos (recoveredEndpoint U pos left right) ≤ pos x := by
  have hmem := endpoint_fold_members U pos left right U.toList hl hr
    (fun x hx => Finset.mem_toList.mp hx)
  have hcoords := endpoint_fold_coordinates pos left right U.toList
  have hb := endpoint_fold_bounds (U.toList.map pos) (pos left) (pos right) hlr
  have hleft : pos (portEndpointFold pos left right U.toList).1 =
      (endpointFold (pos left) (pos right) (U.toList.map pos)).1 :=
    congrArg Prod.fst hcoords
  refine ⟨hmem.1, ?_⟩
  intro x hx
  have hx' : pos x ∈ U.toList.map pos :=
    List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩
  have hbound := (hb.2.2.2 (pos x) hx').1
  change pos (portEndpointFold pos left right U.toList).1 ≤ pos x
  rw [hleft]
  exact hbound

/-- Recovered ranks are the actual order ranks of arbitrary injectively labelled ports. -/
theorem port_rank_eq_natural (U : Finset ℕ) (pos : ℕ → ℕ) (e a : ℕ)
    (he : e ∈ U) (ha : a ∈ U) (hinj : Set.InjOn pos (↑U : Set ℕ))
    (hmin : ∀ b ∈ U, pos e ≤ pos b) :
    portRank U pos e a = portNaturalRank U pos a := by
  classical
  by_cases hae : a = e
  · subst a
    have hf : U.filter (fun b => pos b < pos e) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hb
      exact Nat.not_lt.mpr (hmin b hb)
    simp [portRank, portNaturalRank, hf]
  · have hpa : pos e < pos a := by
      have hne : pos e ≠ pos a := by
        intro hpos
        exact hae (hinj he ha hpos).symm
      exact lt_of_le_of_ne (hmin a ha) hne
    have hsplit : U.filter (fun b => pos b < pos a) =
        insert e (U.filter (fun b => between (pos e) (pos b) (pos a))) := by
      ext b
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hb, hba⟩
        by_cases hbe : b = e
        · exact Or.inl hbe
        · right
          have hne : pos b ≠ pos e := by
            intro hpos
            exact hbe (hinj hb he hpos)
          have hbmin := hmin b hb
          exact ⟨hb, Or.inl ⟨by omega, hba⟩⟩
      · rintro (rfl | ⟨hb, hbetween⟩)
        · exact ⟨he, hpa⟩
        · exact ⟨hb, by
            rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · exact h₂
            · have hbmin := hmin b hb
              omega⟩
    have hn : e ∉ U.filter (fun b => between (pos e) (pos b) (pos a)) := by
      intro heBetween
      rcases (Finset.mem_filter.mp heBetween).2 with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact (Nat.lt_irrefl (pos e)) hl
      · exact (Nat.lt_irrefl (pos e)) hr
    simp [portRank, hae, portNaturalRank, hsplit, hn, Nat.add_comm]

lemma port_natural_rank_strict (U : Finset ℕ) (pos : ℕ → ℕ) {a b : ℕ}
    (ha : a ∈ U) (hab : pos a < pos b) :
    portNaturalRank U pos a < portNaturalRank U pos b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    have hh := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hh.1, hh.2.trans hab⟩
  · intro heq
    have hmem : a ∈ U.filter (fun x => pos x < pos b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← heq] at hmem
    exact (Nat.lt_irrefl (pos a)) (Finset.mem_filter.mp hmem).2

/-- The reconstructed rank comparison recovers every pair of actual port coordinates. -/
theorem port_rank_lt_iff (U : Finset ℕ) (pos : ℕ → ℕ) (e a b : ℕ)
    (he : e ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hinj : Set.InjOn pos (↑U : Set ℕ)) (hmin : ∀ x ∈ U, pos e ≤ pos x) :
    portRank U pos e a < portRank U pos e b ↔ pos a < pos b := by
  rw [port_rank_eq_natural U pos e a he ha hinj hmin,
    port_rank_eq_natural U pos e b he hb hinj hmin]
  constructor
  · intro hlt
    by_contra hn
    have hba : pos b ≤ pos a := Nat.le_of_not_gt hn
    have hsub : U.filter (fun x => pos x < pos b) ⊆
        U.filter (fun x => pos x < pos a) := by
      intro x hx
      have hh := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hh.1, hh.2.trans_le hba⟩
    have hc : portNaturalRank U pos b ≤ portNaturalRank U pos a := Finset.card_le_card hsub
    exact (Nat.not_lt_of_ge hc) hlt
  · exact port_natural_rank_strict U pos ha

/-- Every recovered rank is in the finite index range required by the concrete decoder. -/
theorem port_rank_lt_card (U : Finset ℕ) (pos : ℕ → ℕ) (e a : ℕ)
    (he : e ∈ U) (ha : a ∈ U) (hinj : Set.InjOn pos (↑U : Set ℕ))
    (hmin : ∀ b ∈ U, pos e ≤ pos b) : portRank U pos e a < U.card := by
  rw [port_rank_eq_natural U pos e a he ha hinj hmin]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have haa : a ∈ U.filter (fun x => pos x < pos a) := by rw [heq]; exact ha
  exact (Nat.lt_irrefl (pos a)) (Finset.mem_filter.mp haa).2

/-- The actual rank decoder passes its permutation check on every compatible local order. -/
theorem port_rank_image (U : Finset ℕ) (pos : ℕ → ℕ) (e : ℕ)
    (he : e ∈ U) (hinj : Set.InjOn pos (↑U : Set ℕ))
    (hmin : ∀ b ∈ U, pos e ≤ pos b) :
    U.image (portRank U pos e) = Finset.range U.card := by
  classical
  have hsub : U.image (portRank U pos e) ⊆ Finset.range U.card := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (port_rank_lt_card U pos e a he ha hinj hmin)
  have hir : Set.InjOn (portRank U pos e) (↑U : Set ℕ) := by
    intro a ha b hb hab
    have hpeq : pos a = pos b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hh := (port_rank_lt_iff U pos e a b he ha hb hinj hmin).2 hlt
        omega
      · have hh := (port_rank_lt_iff U pos e b a he hb ha hinj hmin).2 hgt
        omega
    exact hinj ha hb hpeq
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_range, Finset.card_image_of_injOn hir]

/-- Complete local recovery: an actual endpoint and a rank permutation recovering its order. -/
theorem local_order_recovery (U : Finset ℕ) (pos : ℕ → ℕ) (left right : ℕ)
    (hl : left ∈ U) (hr : right ∈ U) (hlr : pos left < pos right)
    (hinj : Set.InjOn pos (↑U : Set ℕ)) :
    let e := recoveredEndpoint U pos left right
    e ∈ U ∧ U.image (portRank U pos e) = Finset.range U.card ∧
      ∀ a ∈ U, ∀ b ∈ U,
        (portRank U pos e a < portRank U pos e b ↔ pos a < pos b) := by
  have hs := recovered_endpoint_spec U pos left right hl hr hlr
  exact ⟨hs.1, port_rank_image U pos _ hs.1 hinj hs.2,
    fun a ha b hb => port_rank_lt_iff U pos _ a b hs.1 ha hb hinj hs.2⟩

end DenseQnet
