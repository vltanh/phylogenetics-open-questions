module

public import Phylogenetics.Tree.Metric
public import Phylogenetics.Hierarchy.Counts
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A quadratic bound for minimal definitive quartet sets (catalogue question dowden2010.3). -/
public noncomputable section
open Finset Phylogenetics Phylogenetics.TreeMetric
open scoped Classical

namespace DefinitiveQuartets

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Coordinates of a symmetric dissimilarity with zero diagonal. -/
abbrev Pair (X : Type*) := {p : Sym2 X // ¬p.IsDiag}
abbrev Dist (X : Type*) := Pair X → ℝ

private def coord (x y : X) : Dist X →ₗ[ℝ] ℝ :=
  if h : x = y then 0 else LinearMap.proj ⟨s(x,y), fun e => h (Sym2.mk_isDiag_iff.mp e)⟩

private def cutDist (A : Finset X) (x y : X) : ℝ := if (x ∈ A ↔ y ∈ A) then 0 else 1

private def cut (A : Finset X) : Dist X := fun p =>
  Sym2.lift ⟨cutDist A, fun x y => by simp only [cutDist, iff_comm (a := x ∈ A)]⟩ p.1

omit [Fintype X] in
private theorem coord_cut (x y : X) (A : Finset X) : coord x y (cut A) = cutDist A x y := by
  by_cases h : x = y
  · subst y; simp [coord, cutDist]
  · simp [coord, h, cut, Sym2.lift_mk]

private structure Listing (q : QuartetTree X) where
  a : X
  b : X
  c : X
  d : X
  distinct : ({a, b, c, d} : Finset X).card = 4
  tree_eq : quartetTree a b c d distinct = q

private def listing (q : QuartetTree X) : Listing q := Classical.choice (by
  obtain ⟨a,b,c,d,h,eq⟩ := exists_eq_quartetTree q
  exact ⟨⟨a,b,c,d,h,eq.symm⟩⟩)

/-- The four-point equation for a selected ordering of the two pairs. -/
private def residual (q : QuartetTree X) : Dist X →ₗ[ℝ] ℝ :=
  let l := listing q
  coord l.a l.c + coord l.b l.d - coord l.a l.d - coord l.b l.c

omit [Fintype X] in
private theorem residual_cut (q : QuartetTree X) (A : Finset X) :
    residual q (cut A) = cutDist A (listing q).a (listing q).c +
      cutDist A (listing q).b (listing q).d - cutDist A (listing q).a (listing q).d -
      cutDist A (listing q).b (listing q).c := by
  simp [residual, coord_cut]

private theorem cut_zero_of_displays {T : Finset (Finset X)} (hs : IsSplitFamily T)
    {q : QuartetTree X} (hq : Displays T q) {C : Finset X} (hC : C ∈ T) :
    residual q (cut C) = 0 := by
  rw [← (listing q).tree_eq, displays_quartetTree_iff hs] at hq
  obtain ⟨A, hA, ha, hb, hc, hd⟩ := hq
  let l := listing q
  have sides : (l.a ∈ C ↔ l.b ∈ C) ∨ (l.c ∈ C ↔ l.d ∈ C) := by
    rcases hs.compatible A hA C hC with h | h | h | h
    · exact Or.inl (iff_of_true (h ha) (h hb))
    · exact Or.inr (iff_of_false (fun t => hc (h t)) (fun t => hd (h t)))
    · exact Or.inl (iff_of_false (disjoint_left.mp h ha) (disjoint_left.mp h hb))
    · have outside {x : X} (hx : x ∉ A) : x ∈ C :=
        (mem_union.mp (show x ∈ A ∪ C from h ▸ mem_univ _)).resolve_left hx
      exact Or.inr (iff_of_true (outside hc) (outside hd))
  rw [residual_cut]
  change cutDist C l.a l.c + cutDist C l.b l.d - cutDist C l.a l.d - cutDist C l.b l.c = 0
  rcases sides with h | h <;> simp only [cutDist, h] <;> ring

private theorem splitFamily_of_binary {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hn : 2 ≤ Fintype.card X) : IsSplitFamily T := by
  obtain ⟨H,hH,hU,-⟩ := hT
  exact (isUnrootedTree_iff hn T).mp ⟨H,hH,hU⟩

private theorem exists_detecting_cut {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hs : IsSplitFamily T) {q : QuartetTree X} (hn : ¬Displays T q) :
    ∃ C ∈ T, residual q (cut C) ≠ 0 := by
  let l := listing q
  obtain ⟨s, hsq, C, hC, hsep⟩ := hT.exists_displays l.distinct
  rw [mem_treesOn.mp hsq] at hsep
  have htwo := s.card_of_mem hsep
  rw [card_inter_four l.distinct] at htwo
  refine ⟨C, hC, ?_⟩
  rw [← l.tree_eq, displays_quartetTree_iff hs] at hn
  rw [residual_cut]
  change cutDist C l.a l.c + cutDist C l.b l.d - cutDist C l.a l.d - cutDist C l.b l.c ≠ 0
  by_cases ha : l.a ∈ C <;> by_cases hb : l.b ∈ C <;>
    by_cases hc : l.c ∈ C <;> by_cases hd : l.d ∈ C <;>
    norm_num [ha, hb, hc, hd] at htwo <;> norm_num [cutDist, ha, hb, hc, hd]
  · exact hn ⟨C, hC, ha, hb, hc, hd⟩
  · exact hn ⟨Cᶜ, hs.compl_mem C hC, mem_compl.mpr ha, mem_compl.mpr hb,
      fun h => mem_compl.mp h hc, fun h => mem_compl.mp h hd⟩

/-- All quartet residuals, as a single linear map. -/
private def equations (Q : Finset (QuartetTree X)) : Dist X →ₗ[ℝ] (Q → ℝ) :=
  LinearMap.pi (fun q => residual q.1)

/-- Every member has a binary tree that displays the other quartets and violates this one. -/
def Irredundant (Q : Finset (QuartetTree X)) : Prop :=
  ∀ q ∈ Q, ∃ U, IsBinaryTree U ∧ ¬Displays U q ∧ ∀ s ∈ Q, s ≠ q → Displays U s

private theorem equations_surjective (hn : 2 ≤ Fintype.card X) {Q : Finset (QuartetTree X)}
    (hQ : Irredundant Q) : Function.Surjective (equations Q) := by
  have hw (q : Q) : ∃ v : Dist X, equations Q v = Pi.single q 1 := by
    obtain ⟨U,hU,hfail,hothers⟩ := hQ q.1 q.2
    have hs := splitFamily_of_binary hU hn
    obtain ⟨C,hC,hdetect⟩ := exists_detecting_cut hU hs hfail
    refine ⟨(residual q.1 (cut C))⁻¹ • cut C, ?_⟩
    ext s
    change residual s.val _ = _
    by_cases h : s = q
    · subst s
      simp [map_smul, hdetect]
    · have hz := cut_zero_of_displays hs (hothers _ s.2 (fun e => h (Subtype.ext e))) hC
      simp [map_smul, hz, Pi.single_eq_of_ne h]
  choose v hv using hw
  intro b
  refine ⟨∑ q, b q • v q, ?_⟩
  ext i
  simp [map_sum, map_smul, hv, Finset.sum_apply, Pi.single_apply]

private def edges (T : Finset (Finset X)) (r : X) := T.filter fun C => r ∉ C

private theorem card_edges {T : Finset (Finset X)} (hT : IsBinaryTree T) (hn : 2 ≤ Fintype.card X)
    (r : X) : (edges T r).card = 2 * Fintype.card X - 3 := by
  have hs := splitFamily_of_binary hT hn
  have he : (T.filter (fun C => r ∈ C)).card = (edges T r).card := by
    apply card_nbij' compl compl
    · intro C hC
      obtain ⟨hC,hr⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨hs.compl_mem _ hC, by simpa using hr⟩
    · intro C hC
      obtain ⟨hC,hr⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨hs.compl_mem _ hC, mem_compl.mpr hr⟩
    · exact fun _ _ => compl_compl _
    · exact fun _ _ => compl_compl _
  have hh := T.card_filter_add_card_filter_not (fun C => r ∈ C)
  change _ + (edges T r).card = _ at hh
  rw [he] at hh
  obtain ⟨H,hH,rfl,hb⟩ := hT
  have hcard := counts_card_unroot (isBinaryHierarchy_iff_card_childClusters.mpr ⟨hH,hb⟩) hn
  omega

private def metricMap (T : Finset (Finset X)) (r : X) :
    (edges T r → ℝ) →ₗ[ℝ] Dist X :=
  ∑ C : edges T r, (LinearMap.proj C : (_ → ℝ) →ₗ[ℝ] ℝ).smulRight (cut C.val)

private def weight (T : Finset (Finset X)) (r : X) (z : edges T r → ℝ) (A : Finset X) : ℝ :=
  let C := if r ∈ A then Aᶜ else A
  if h : C ∈ edges T r then z ⟨C,h⟩ else 0

private theorem weight_compl (T : Finset (Finset X)) (r : X) (z : edges T r → ℝ)
    (A : Finset X) : weight T r z Aᶜ = weight T r z A := by
  by_cases hr : r ∈ A <;> simp [weight, hr]

private theorem weight_edge (T : Finset (Finset X)) (r : X) (z : edges T r → ℝ)
    (C : edges T r) : weight T r z C.val = z C := by
  simp [weight, (mem_filter.mp C.2).2, C.2]

private theorem coord_metricMap {T : Finset (Finset X)} (hs : IsSplitFamily T) (r : X)
    (z : edges T r → ℝ) (x y : X) :
    coord x y (metricMap T r z) = treeMetric T (weight T r z) x y := by
  rw [treeMetric_eq_sum_avoiding hs (fun A _ => weight_compl T r z A) x y r]
  change _ = ∑ C ∈ edges T r, _
  rw [← Finset.sum_coe_sort]
  simp only [metricMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    map_sum, map_smul, coord_cut]
  apply Finset.sum_congr rfl
  intro C _
  rw [weight_edge]
  by_cases h : x ∈ C.val ↔ y ∈ C.val <;> simp [cutDist, h]

private theorem metricMap_injective {T : Finset (Finset X)} (hs : IsSplitFamily T) (r : X) :
    Function.Injective (metricMap T r) := by
  intro z z' he
  have hm : treeMetric T (weight T r z) = treeMetric T (weight T r z') := by
    funext x y
    rw [← coord_metricMap hs, ← coord_metricMap hs, he]
  ext C
  obtain ⟨x,x',y,y',hf⟩ := weight_eq_fourPoint hs (mem_filter.mp C.2).1
  have h1 := hf (fun A _ => weight_compl T r z A)
  have h2 := hf (fun A _ => weight_compl T r z' A)
  rw [hm, h2, weight_edge, weight_edge] at h1
  linarith

private theorem equations_metricMap {T : Finset (Finset X)} (hs : IsSplitFamily T)
    (r : X) {Q : Finset (QuartetTree X)} (hQ : ∀ q ∈ Q, Displays T q) (z : edges T r → ℝ) :
    equations Q (metricMap T r z) = 0 := by
  ext q
  change residual q.val _ = 0
  simp only [metricMap, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul]
  exact Finset.sum_eq_zero fun C _ => by
    rw [cut_zero_of_displays hs (hQ _ q.2) (mem_filter.mp C.2).1, smul_zero]

/-- A compatible, irredundant system on n taxa has at most (n−2 choose 2) quartets. -/
theorem card_le_of_irredundant {Q : Finset (QuartetTree X)} (hn : 4 ≤ Fintype.card X)
    (hI : Irredundant Q) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hQ : ∀ q ∈ Q, Displays T q) : Q.card ≤ (Fintype.card X - 2).choose 2 := by
  obtain ⟨r⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have h2 : 2 ≤ Fintype.card X := by omega
  have hs := splitFamily_of_binary hT h2
  let F := equations Q
  let G := (metricMap T r).codRestrict (LinearMap.ker F) (equations_metricMap hs r hQ)
  have hinj : Function.Injective G := fun a b h =>
    metricMap_injective hs r (congrArg Subtype.val h)
  have hd := LinearMap.finrank_le_finrank_of_injective (f := G) hinj
  change Module.finrank ℝ (edges T r → ℝ) ≤ Module.finrank ℝ (LinearMap.ker F) at hd
  have hr := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (equations_surjective h2 hI), finrank_top] at hr
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Sym2.card_subtype_not_diag]
    at hr hd
  rw [card_edges hT h2] at hd
  let k := Fintype.card X - 2
  have hk : Fintype.card X = k + 1 + 1 := by dsimp [k]; omega
  have hc : (Fintype.card X).choose 2 = k.choose 2 + (2 * Fintype.card X - 3) := by
    rw [hk, Nat.choose_succ_succ (k+1) 1, Nat.choose_succ_succ k 1]
    simp only [Nat.choose_one_right, Nat.reduceSucc]
    omega
  change Q.card ≤ k.choose 2
  omega

/-- Definitiveness and deletion-minimality on the same fixed leaf set X. -/
def MinimalDefinitive (Q : Finset (QuartetTree X)) : Prop :=
  (∃! T, IsBinaryTree T ∧ ∀ s ∈ Q, Displays T s) ∧
  ∀ q ∈ Q, ¬ ∃! T, IsBinaryTree T ∧ ∀ s ∈ Q.erase q, Displays T s

/-- The quadratic bound for inclusion-minimal definitive quartet sets. -/
theorem minimalDefinitive_card_le {Q : Finset (QuartetTree X)}
    (hn : 4 ≤ Fintype.card X) (h : MinimalDefinitive Q) :
    Q.card ≤ (Fintype.card X - 2).choose 2 := by
  obtain ⟨⟨T,⟨hT,hfull⟩,huniq⟩,hmin⟩ := h
  apply card_le_of_irredundant hn _ hT hfull
  intro q hq
  by_contra! hno
  apply hmin q hq
  refine ⟨T, ⟨hT, fun s hs => hfull _ (mem_of_mem_erase hs)⟩, ?_⟩
  rintro U ⟨hU,hrest⟩
  apply huniq U
  refine ⟨hU, fun s hs => ?_⟩
  by_cases e : s = q
  · subst s
    by_contra hmiss
    obtain ⟨s,hs,hne,hnod⟩ := hno U hU hmiss
    exact hnod (hrest s (mem_erase.mpr ⟨hne,hs⟩))
  · exact hrest s (mem_erase.mpr ⟨e,hs⟩)

/-- A minimal incompatibility certificate costs at most one further quartet. -/
theorem minimalIncompatible_card_le {Q : Finset (QuartetTree X)} (hn : 4 ≤ Fintype.card X)
    (hbad : ¬ ∃ U, IsBinaryTree U ∧ ∀ s ∈ Q, Displays U s)
    (hdel : ∀ q ∈ Q, ∃ U, IsBinaryTree U ∧ ∀ s ∈ Q.erase q, Displays U s) :
    Q.card ≤ (Fintype.card X - 2).choose 2 + 1 := by
  by_cases h : Q.Nonempty
  · obtain ⟨q,hq⟩ := h
    obtain ⟨T,hT,hQ⟩ := hdel q hq
    have hi : Irredundant (Q.erase q) := by
      intro s hs
      obtain ⟨U,hU,hu⟩ := hdel s (mem_of_mem_erase hs)
      refine ⟨U, hU, ?_, fun u hmem hne => hu _ (mem_erase.mpr ⟨hne, mem_of_mem_erase hmem⟩)⟩
      intro hpass
      apply hbad
      refine ⟨U,hU, fun u huQ => ?_⟩
      by_cases e : u = s
      · exact e ▸ hpass
      · exact hu _ (mem_erase.mpr ⟨e,huQ⟩)
    have hb := card_le_of_irredundant hn hi hT hQ
    have hc := card_erase_add_one hq
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

end DefinitiveQuartets
