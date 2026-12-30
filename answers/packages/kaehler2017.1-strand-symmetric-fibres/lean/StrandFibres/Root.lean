module

public import StrandFibres.Canopy

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {X ι : Type*} [Nonempty X] [Fintype ι]
variable {c : Equiv.Perm ι} {T U : Process X ι} {Z : Evidence X ι}

theorem root_against_pair (hT : Admissible c T) (hU : Admissible c U)
    (h : ∀ x y, x ≠ y → pairLaw T x y = pairLaw U x y)
    (x y : X) (ht : T.shape.common x y = Set.univ) :
    ∃ ρ : Equiv.Perm ι, Supports c T.prior (marginal U (U.shape.common x y)) ρ ∧
      Aligned (down T {x}) (arm U x y) ρ ∧
      Aligned (down T {y}) (U.path (U.shape.common x y) {y}) ρ := by
  have hx := h x y (T.shape.distinct x y ht)
  unfold pairLaw splitLaw arm at hx
  rw [ht,hT.marginal_top] at hx
  obtain ⟨ha,sa⟩ := hT.valid_down _ (T.shape.single x)
  obtain ⟨hb,sb⟩ := hT.valid_down _ (T.shape.single y)
  obtain ⟨hd,sd⟩ := hU.valid_first x y
  obtain ⟨he,se⟩ := hU.valid_last x y
  exact identify_pair c _ _ _ _ _ _ (hU.positive _ ⟨x,y,rfl⟩) hT.simple
    ha.1 hb hd he.1 sa sb sd se hx

theorem root_bound (hT : Admissible c T) (hU : Admissible c U)
    (h : ∀ x y, x ≠ y → pairLaw T x y = pairLaw U x y) :
    intensity c T.prior ≤ intensity c U.prior := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,hne,ht⟩ := T.shape.across x
  obtain ⟨ρ,hρ,_⟩ := root_against_pair hT hU h x y ht
  rw [transport_intensity c _ _ ρ hρ]
  by_cases hu : U.shape.common x y = Set.univ
  · rw [hu,hU.marginal_top]
  · exact (hU.decreases x y hne hu).le

theorem across_imp (hT : Admissible c T) (hU : Admissible c U)
    (h : ∀ x y, x ≠ y → pairLaw T x y = pairLaw U x y)
    (x y : X) (ht : T.shape.common x y = Set.univ) :
    U.shape.common x y = Set.univ := by
  by_contra hu
  have hb := root_bound hU hT (fun i j hij => (h i j hij).symm)
  obtain ⟨ρ,hρ,_⟩ := root_against_pair hT hU h x y ht
  rw [transport_intensity c _ _ ρ hρ] at hb
  exact not_le_of_gt (hU.decreases x y (T.shape.distinct _ _ ht) hu) hb

/-- `thm:root` Pair marginals identify the root split relation and the root channels to leaves. -/
theorem root_resolution (c : Equiv.Perm ι) (T U : Process X ι)
    (hT : Admissible c T) (hU : Admissible c U)
    (h : ∀ x y, x ≠ y → pairLaw T x y = pairLaw U x y) :
    (∀ x y, T.shape.common x y = Set.univ ↔ U.shape.common x y = Set.univ) ∧
      ∃ ρ : Equiv.Perm ι, Supports c T.prior U.prior ρ ∧
        ∀ x, Aligned (down T {x}) (down U {x}) ρ := by
  have ht := across_imp hT hU h
  have halign (x : X) : ∃ ρ : Equiv.Perm ι, Supports c T.prior U.prior ρ ∧
      Aligned (down T {x}) (down U {x}) ρ := by
    obtain ⟨y,_,hy⟩ := T.shape.across x
    obtain ⟨ρ,hρ,hA,_⟩ := root_against_pair hT hU h x y hy
    rw [ht x y hy,hU.marginal_top] at hρ
    unfold arm at hA
    rw [ht x y hy] at hA
    exact ⟨ρ,hρ,hA⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨ρ,hρ,_⟩ := halign x
  refine ⟨fun i j => ⟨ht i j,across_imp hU hT (fun a b hab => (h a b hab).symm) i j⟩,
    ρ,hρ,?_⟩
  intro y
  obtain ⟨τ,hτ,hA⟩ := halign y
  rwa [support_unique c _ _ ρ τ hU.simple hρ hτ]

theorem conditional_recovery (hT : Admissible c T)
    (gT : Generates T Z) (gU : Generates U Z)
    (ac : ∀ x y, T.shape.common x y = Set.univ ↔ U.shape.common x y = Set.univ)
    (ρ : Equiv.Perm ι) (hρ : Supports c T.prior U.prior ρ)
    (ha : ∀ x, Aligned (down T {x}) (down U {x}) ρ)
    (x y : X) (hn : x ≠ y) (hp : T.shape.common x y ≠ Set.univ) (r : ι) :
    conditionalPair T x y r = conditionalPair U x y (ρ r) := by
  obtain ⟨z,_,hz⟩ := T.shape.across x
  have he := (gT.triples x y z hn hp hz).symm.trans
    (gU.triples x y z hn (mt (ac x y).mpr hp) ((ac x z).mp hz))
  funext j k
  have hh : (fun i => T.prior i * conditionalPair T x y i j k) =
      (fun i => T.prior i * conditionalPair U x y (ρ i) j k) := by
    apply flow_injective (hT.valid_down _ (T.shape.single z)).1.2.1
    funext l
    refine (congrFun (congrFun (congrFun he j) k) l).trans ?_
    symm
    apply Fintype.sum_equiv ρ
    intro i
    dsimp only
    rw [(hρ i).1,ha z i l]
  exact mul_left_cancel₀ (hT.prob.1 r).ne' (congrFun hh r)

/-- `thm:branches` Outgroup triples recover root channels to branching clades up to permutations. -/
theorem resolve_branches (c : Equiv.Perm ι) (T U : Process X ι) (Z : Evidence X ι)
    (hT : Admissible c T) (hU : Admissible c U) (gT : Generates T Z) (gU : Generates U Z) :
    ∃ ρ : Equiv.Perm ι, Supports c T.prior U.prior ρ ∧
      (∀ x, Aligned (down T {x}) (down U {x}) ρ) ∧
      ∀ x y, x ≠ y → ∃ τ : Equiv.Perm ι,
        Correspond (down T (T.shape.common x y)) (down U (U.shape.common x y)) ρ τ := by
  have hh x y hn := (gT.pairs x y hn).symm.trans (gU.pairs x y hn)
  obtain ⟨ac,ρ,hρ,ha⟩ := root_resolution c T U hT hU hh
  refine ⟨ρ,hρ,ha,?_⟩
  intro x y hn
  by_cases ht : T.shape.common x y = Set.univ
  · refine ⟨ρ,?_⟩
    rw [ht,(ac x y).mp ht]
    unfold down
    rw [hT.refl _ T.shape.whole,hU.refl _ U.shape.whole]
    intro i j
    simp [identityTable]
  have hv := conditional_recovery hT gT gU ac ρ hρ ha x y hn ht
  have hm := (hT.valid_down _ (show Node T.shape (T.shape.common x y) from ⟨x,y,rfl⟩)).1
  have hp := hT.positive _ (show Node T.shape (T.shape.common x y) from ⟨x,y,rfl⟩)
  have hq := hU.positive _ (show Node U.shape (U.shape.common x y) from ⟨x,y,rfl⟩)
  obtain ⟨τ,_,he,_⟩ := identify_views _ _ _ (fun r => down U (U.shape.common x y) (ρ r))
    (arm T x y) (T.path (T.shape.common x y) {y}) (arm U x y)
    (U.path (U.shape.common x y) {y}) hq (flow_separated hm.2.1 _ hp)
    (hT.valid_first x y).1.1 (hT.valid_last x y).1 (hU.valid_first x y).1
    (hU.valid_last x y).1.1 (hh x y hn) hv
  exact ⟨τ,he⟩

end StrandFibres
