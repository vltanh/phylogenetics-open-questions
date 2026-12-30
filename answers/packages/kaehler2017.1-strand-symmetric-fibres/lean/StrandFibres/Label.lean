module

public import StrandFibres.LabelDefs
public import StrandFibres.Recover

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {X ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- `lem:order` Strict diagonal maxima in each column determine the row order. -/
theorem dlc_order (A : Table ι) (σ : Equiv.Perm ι) (hA : DiagonallyLargest A)
    (hs : DiagonallyLargest (fun i => A (σ i))) : σ = Equiv.refl ι := by
  ext j
  by_contra hn
  have h : σ.symm j ≠ j := by
    intro he
    exact hn (show σ j = j by rw [← he,Equiv.apply_symm_apply,he])
  have hh := hs j (σ.symm j) h
  dsimp only at hh
  rw [Equiv.apply_symm_apply] at hh
  exact (not_lt_of_ge (hA j (σ j) hn).le) hh

variable [Nonempty X] {T U : Process X ι} {ρ : Set X → Equiv.Perm ι}

theorem marginal_matching (h : Labelling T U ρ) (C : Set X) (hc : Node T.shape C)
    (j : ι) : marginal T C j = marginal U C (ρ C j) := by
  apply Fintype.sum_equiv (ρ Set.univ)
  intro i
  rw [h.2.1 i,down,down,h.2.2 _ _ T.shape.whole hc (Set.subset_univ _) i j]

theorem link_matching (h : Labelling T U ρ) (C D : Set X)
    (hc : Node T.shape C) (hd : Node T.shape D) (cmp : D ⊆ C ∨ C ⊆ D) :
    Correspond (link T C D) (link U C D) (ρ C) (ρ D) := by
  by_cases hs : D ⊆ C
  · rw [link,link,ite_eq_left hs,ite_eq_left hs]
    exact h.2.2 C D hc hd hs
  · intro i j
    simp only [link,ite_eq_right hs,marginal_matching h C hc i,marginal_matching h D hd j,
      h.2.2 D C hd hc (cmp.resolve_left hs) j i]

/-- `lem:order` An anchoring chain fixes each state order, including along reversed links. -/
theorem identify_order (T U : Process X ι) (ρ : Set X → Equiv.Perm ι)
    (probe : Set X → Set X → Prop) (classOf : Set X → Set X → Table ι → Prop)
    (he : SameTopology T U) (h : Labelling T U ρ)
    (oT : Ordered T probe classOf) (oU : Ordered U probe classOf) :
    Identical T U := by
  have nodes (C : Set X) (hc : Node T.shape C) : Node U.shape C := by
    unfold Node at hc ⊢
    rwa [← show T.shape.common = U.shape.common from he]
  have ordered (C : Set X) (hc : Node T.shape C) : ρ C = Equiv.refl ι := by
    have ha := oT.reaches C hc
    clear hc
    induction ha with
    | tip x => exact h.1 x
    | @pass C D hC hD cmp used good _ ih =>
      apply oU.compatible C D (nodes C hC) (nodes D hD) used
      have hh : (fun i => link U C D (ρ C i)) = link T C D := by
        funext i j
        have hs := link_matching h C D hC hD cmp i j
        rw [ih] at hs
        exact hs.symm
      rwa [hh]
  refine ⟨he,?_,?_⟩
  · funext i
    have hpi := h.2.1 i
    rwa [ordered _ T.shape.whole] at hpi
  · intro C D hc hd hs
    have hp := h.2.2 C D hc hd hs
    rw [ordered _ hc,ordered _ hd] at hp
    exact funext fun i => funext (hp i)

/-- `thm:rooted` A common marginal table identifies the ordered rooted process. -/
theorem rooted_identification (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (probe : Set X → Set X → Prop) (classOf : Set X → Set X → Table ι → Prop)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z)
    (oT : Ordered T probe classOf) (oU : Ordered U probe classOf) :
    Identical T U := by
  obtain ⟨he,ρ,hρ⟩ := recover_channels c T U Z hT hU gT gU
  exact identify_order T U ρ probe classOf he hρ oT oU

omit [Nonempty X] in
/-- `thm:paths` Every compatible permutation commutes with strand complementation. -/
theorem labels_commute (c : Equiv.Perm ι) (T U : Process X ι)
    (hT : Admissible c T) (hU : Admissible c U)
    (ρ : Set X → Equiv.Perm ι) (he : SameTopology T U) (h : Labelling T U ρ)
    (C : Set X) (hc : Node T.shape C) (i : ι) :
    ρ C (c i) = c (ρ C i) := by
  obtain ⟨x,y,hxy⟩ := hc
  have hu : Node U.shape C := by
    refine ⟨x,y,?_⟩
    rwa [← show T.shape.common = U.shape.common from he]
  have hs : {x} ⊆ C := Set.singleton_subset_iff.mpr (hxy ▸ T.shape.mem x y)
  have nc : Node T.shape C := ⟨x,y,hxy⟩
  obtain ⟨hb,sb⟩ := hU.valid _ _ hu (U.shape.single x) hs
  have sa := (hT.valid _ _ nc (T.shape.single x) hs).2
  have ha := h.2.2 _ _ nc (T.shape.single x) hs
  rw [h.1 x] at ha
  have roweq : U.path C {x} (ρ C (c i)) = U.path C {x} (c (ρ C i)) := by
    funext k
    obtain ⟨j,rfl⟩ := c.surjective k
    simpa only [Equiv.refl_apply,sa i j,sb (ρ C i) j] using
      ((ha (c i) (c j)).symm.trans ((sa i j).trans (ha i j)))
  have hdelta := flow_injective hb.2.1
    (show flow (identityTable ι (ρ C (c i))) (U.path C {x}) =
      flow (identityTable ι (c (ρ C i))) (U.path C {x}) by rw [flow_delta,flow_delta,roweq])
  by_contra hn
  have hh := congrFun hdelta (c (ρ C i))
  simp [identityTable,hn] at hh

end StrandFibres
