module

public import FastTree.Counts

@[expose] public section

namespace FastTree

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {H : Hierarchy V} {x y z : V}

omit [Fintype V] [LinearOrder V] in
theorem displays_swap (h : Displays H x y z) : Displays H y x z := by
  obtain ⟨C, hC, hx, hy, hz⟩ := h
  exact ⟨C, hC, hy, hx, hz⟩

omit [LinearOrder V] in
theorem displays_incompatible (ht : IsTree H) (h : Displays H x y z) :
    ¬Displays H x z y := by
  obtain ⟨C, hC, hx, hy, hz⟩ := h
  rintro ⟨D, hD, hx', hz', hy'⟩
  rcases ht.2.2 C hC D hD with hCD | hDC | hd
  · exact hy' (hCD hy)
  · exact hz (hDC hz')
  · exact (disjoint_left.mp hd) hx hx'

omit [Fintype V] [LinearOrder V] in
theorem reflected_symm (H : Hierarchy V) (x y z : V) :
    reflected H x y z ↔ reflected H y x z := by
  constructor <;> rintro ⟨hxy, hxz, hyz, h⟩
  · exact ⟨hxy.symm, hyz, hxz, displays_swap h⟩
  · exact ⟨hxy.symm, hyz, hxz, displays_swap h⟩

theorem reflective_weight (hH : Reflective H) (x y : V) (hxy : x ≠ y) :
    closeness (reflected H) x y =
      2*positive (reflected H) x y - Fintype.card V + 2 := by
  classical
  have point (z : V) :
      (if reflected H x y z then (1 : ℤ) else 0) +
      (if reflected H x z y then 1 else 0) +
      (if reflected H y z x then 1 else 0) =
        1 - (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
    by_cases hxz : x = z
    · subst z; simp [reflected, hxy, hxy.symm]
    by_cases hyz : y = z
    · subst z; simp [reflected, hxy, hxy.symm]
    have hzx : z ≠ x := fun h => hxz h.symm
    have hzy : z ≠ y := fun h => hyz h.symm
    have cover := hH.2 x y z hxy hxz hyz
    have ex₁ : Displays H x y z → ¬Displays H x z y := displays_incompatible hH.1
    have ex₂ : Displays H x y z → ¬Displays H y z x := fun h =>
      displays_incompatible hH.1 (displays_swap h)
    have ex₃ : Displays H x z y → ¬Displays H y z x := fun h h' =>
      displays_incompatible hH.1 (displays_swap h) (displays_swap h')
    rcases cover with h | h | h
    · simp [reflected, hxy, hxz, hyz, h, ex₁ h, ex₂ h, hzx, hzy]
    · have hn : ¬Displays H x y z := fun h' => ex₁ h' h
      simp [reflected, hxy, hxz, hyz, h, hn, ex₃ h, hzx, hzy]
    · have hn₁ : ¬Displays H x y z := fun h' => ex₂ h' h
      have hn₂ : ¬Displays H x z y := fun h' => ex₃ h' h
      simp [reflected, hxy, hxz, hyz, h, hn₁, hn₂, hzx, hzy,
        hxy.symm]
  have total : positive (reflected H) x y +
      positive (fun a b c => reflected H a c b) x y +
      positive (fun a b c => reflected H b c a) x y = (Fintype.card V : ℤ)-1-1 := by
    unfold positive
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp_rw [point]
    rw [sum_sub_distrib, sum_sub_distrib]
    simp
  unfold closeness
  linarith

omit [LinearOrder V] in
theorem positive_card (R : V → V → V → Prop) (x y : V) [DecidablePred (R x y)] :
    positive R x y = ((univ.filter (R x y)).card : ℤ) := by
  classical
  calc
    positive R x y = ∑ z ∈ univ.filter (R x y), (1 : ℤ) := by
      unfold positive
      rw [sum_filter]
      apply sum_congr rfl
      intro z _
      split_ifs <;> simp_all
    _ = _ := by simp

/-- A least cluster containing two leaves exists without assuming an LCA oracle. -/
theorem least_cluster (ht : IsTree H) (x y : V) :
    ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧
      ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D := by
  classical
  have ex : ∃ m : ℕ, ∃ C ∈ H, x ∈ C ∧ y ∈ C ∧ C.card = m :=
    ⟨univ.card, univ, ht.1, mem_univ x, mem_univ y, rfl⟩
  obtain ⟨C, hC, hx, hy, hc⟩ := Nat.find_spec ex
  refine ⟨C, hC, hx, hy, ?_⟩
  intro D hD hxD hyD
  have hmin : C.card ≤ D.card := by
    rw [hc]
    exact Nat.find_min' ex ⟨D, hD, hxD, hyD, rfl⟩
  rcases ht.2.2 C hC D hD with hCD | hDC | hd
  · exact hCD
  · have he : D = C := eq_of_subset_of_card_le hDC hmin
    simpa only [he] using (Subset.refl C)
  · exact False.elim ((disjoint_left.mp hd) hx hxD)

/-- Exact source score formula: N+2 minus twice the LCA-cluster size. -/
theorem reflective_lca_weight (hH : Reflective H) (x y : V) (hxy : x ≠ y)
    (C : Finset V) (hC : C ∈ H) (hx : x ∈ C) (hy : y ∈ C)
    (hmin : ∀ D ∈ H, x ∈ D → y ∈ D → C ⊆ D) :
    closeness (reflected H) x y = (Fintype.card V : ℤ)+2-2*C.card := by
  classical
  have iffC (z : V) : reflected H x y z ↔ z ∉ C := by
    constructor
    · rintro ⟨_, _, _, D, hD, hxD, hyD, hzD⟩
      exact fun hz => hzD (hmin D hD hxD hyD hz)
    · intro hz
      refine ⟨hxy, ?_, ?_, C, hC, hx, hy, hz⟩
      · intro h; subst z; exact hz hx
      · intro h; subst z; exact hz hy
  have hp : positive (reflected H) x y = (Fintype.card V : ℤ)-C.card := by
    unfold positive
    simp_rw [iffC]
    have point (z : V) : (if z ∉ C then (1 : ℤ) else 0) =
        1-(if z ∈ C then 1 else 0) := by by_cases h : z ∈ C <;> simp [h]
    simp_rw [point]
    rw [sum_sub_distrib]
    have hc : (∑ z : V, if z ∈ C then (1 : ℤ) else 0) = C.card := by
      calc
        _ = ∑ z ∈ C, (1 : ℤ) := by simp
        _ = _ := by simp
    rw [hc]
    simp
  rw [reflective_weight hH x y hxy, hp]
  ring

/-- Every edge crossing a true cluster has strictly smaller refined closeness
than every distinct-leaf pair inside that cluster. -/
theorem reflective_crossing_lower (hH : Reflective H)
    (C : Finset V) (hC : C ∈ H) (x y u v : V)
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) (hu : u ∈ C) (hv : v ∉ C) :
    closeness (reflected H) u v < closeness (reflected H) x y := by
  classical
  have huv : u ≠ v := by intro h; subst v; exact hv hu
  let A := univ.filter (reflected H u v)
  let B := univ.filter (reflected H x y)
  have sub : A ⊆ B := by
    intro z hz
    obtain ⟨_, _, _, D, hD, huD, hvD, hzD⟩ := (mem_filter.mp hz).2
    have hCD : C ⊆ D := by
      rcases hH.1.2.2 C hC D hD with h | h | hd
      · exact h
      · exact False.elim (hv (h hvD))
      · exact False.elim ((disjoint_left.mp hd) hu huD)
    apply mem_filter.mpr
    refine ⟨mem_univ _, hxy, ?_, ?_, D, hD, hCD hx, hCD hy, hzD⟩
    · intro h; subst z; exact hzD (hCD hx)
    · intro h; subst z; exact hzD (hCD hy)
  have hvB : v ∈ B := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, hxy, ?_, ?_, C, hC, hx, hy, hv⟩
    · intro h; subst v; exact hv hx
    · intro h; subst v; exact hv hy
  have hvA : v ∉ A := by simp [A, reflected]
  have proper : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
    intro he; exact hvA (he.symm ▸ hvB)⟩
  have hc : (A.card : ℤ) < B.card := by exact_mod_cast card_lt_card proper
  have hp : positive (reflected H) u v < positive (reflected H) x y := by
    simpa [positive_card, A, B] using hc
  rw [reflective_weight hH u v huv, reflective_weight hH x y hxy]
  linarith

/-- All tie orders preserve every triplet of a reflective input. -/
theorem reflective_preserved (hH : Reflective H) (r : Ranking V)
    (hs : Sorted (closeness (reflected H)) r)
    (x y z : V) (h : reflected H x y z) : Displays (output r) x y z := by
  obtain ⟨hxy, hxz, hyz, C, hC, hx, hy, hz⟩ := h
  let t : Fin (Fintype.card (Edge V)+1) :=
    ⟨time r x y+1, by have := time_lt r hxy; omega⟩
  apply (output_displays_iff r x y z).mpr
  refine ⟨t, .single ⟨hxy, Nat.lt_succ_self _⟩, ?_⟩
  intro hreach
  apply hz
  apply reach_stays hx _ hreach
  intro u hu v huv
  by_contra hv
  have hW := reflective_crossing_lower hH C hC x y u v hx hy hxy hu hv
  have htime := hs x y u v hxy huv.1 hW
  have := huv.2
  dsimp only [t] at this
  omega

/-- Exact equality of the full displayed triplet sets, hence factor one and
recovery of the binary source topology in its triplet representation. -/
theorem reflective_exact [Nonempty V] (hH : Reflective H) (r : Ranking V)
    (hs : Sorted (closeness (reflected H)) r) (x y z : V) :
    reflected (output r) x y z ↔ reflected H x y z := by
  constructor
  · rintro ⟨hxy, hxz, hyz, hout⟩
    refine ⟨hxy, hxz, hyz, ?_⟩
    rcases hH.2 x y z hxy hxz hyz with h | h | h
    · exact h
    · have h' := reflective_preserved hH r hs x z y ⟨hxz, hxy, hyz.symm, h⟩
      exact False.elim (displays_incompatible (output_isTree r) hout h')
    · have h' := reflective_preserved hH r hs y z x ⟨hyz, hxy.symm, hxz.symm, h⟩
      exact False.elim (displays_incompatible (output_isTree r) (displays_swap hout) h')
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, reflective_preserved hH r hs x y z h⟩

end FastTree
