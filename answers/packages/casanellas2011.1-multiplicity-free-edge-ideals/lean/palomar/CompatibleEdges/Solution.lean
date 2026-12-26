import Mathlib

universe u v w z

/-! Compatible edge connectivity and its proofs. -/

-- BEGIN SOURCE MODULE Defs

/-! Local cells record vertex states and the colours on incident edges. -/


namespace CompatibleEdgesChallenge

mutual
  inductive Tree (L : Type u) : Type u where
    | node (label : L) (children : Forest L) : Tree L
  inductive Forest (L : Type u) : Type u where
    | nil : Forest L
    | cons (first : Tree L) (rest : Forest L) : Forest L
end

mutual
  def TConfig {L : Type u} (A : Type v) : Tree L → Type v
    | .node _ f => A × FConfig A f
  def FConfig {L : Type u} (A : Type v) : Forest L → Type v
    | .nil => PUnit
    | .cons t f => TConfig A t × FConfig A f
end

mutual
  def tNodes {L : Type u} : Tree L → ℕ
    | .node _ f => 1 + fNodes f
  def fNodes {L : Type u} : Forest L → ℕ
    | .nil => 0
    | .cons t f => tNodes t + fNodes f
end

def root {L : Type u} {A : Type v} : {t : Tree L} → TConfig A t → A
  | .node _ _, x => x.1

def colors {L : Type u} {A : Type v} {C : Type w} (cin : A → C) :
    (f : Forest L) → FConfig A f → List C
  | .nil, _ => []
  | .cons _ f, x => cin (root x.1) :: colors cin f x.2

mutual
  def ValidT {L : Type u} {A : Type v} {C : Type w}
      (cin : A → C) (cout : A → List C) (allowed : L → A → Prop) :
      (t : Tree L) → TConfig A t → Prop
    | .node l f, x => allowed l x.1 ∧ ValidF cin cout allowed f x.2 ∧
        colors cin f x.2 = cout x.1
  def ValidF {L : Type u} {A : Type v} {C : Type w}
      (cin : A → C) (cout : A → List C) (allowed : L → A → Prop) :
      (f : Forest L) → FConfig A f → Prop
    | .nil, _ => True
    | .cons t f, x => ValidT cin cout allowed t x.1 ∧ ValidF cin cout allowed f x.2
end

/-- Equality of two finite multisets, expressed by a bijection of their row indices.
The same cell may appear repeatedly; this does not require distinct rows. -/
def SameRows {I : Type z} {A : Type v} (a b : I → A) : Prop :=
  ∃ σ : Equiv.Perm I, ∀ i, a (σ i) = b i

mutual
  def MarginsT {L : Type u} {A : Type v} {I : Type z} :
      (t : Tree L) → (I → TConfig A t) → (I → TConfig A t) → Prop
    | .node _ f, a, b => SameRows (fun i => (a i).1) (fun i => (b i).1) ∧
        MarginsF f (fun i => (a i).2) (fun i => (b i).2)
  def MarginsF {L : Type u} {A : Type v} {I : Type z} :
      (f : Forest L) → (I → FConfig A f) → (I → FConfig A f) → Prop
    | .nil, _, _ => True
    | .cons t f, a, b => MarginsT t (fun i => (a i).1) (fun i => (b i).1) ∧
        MarginsF f (fun i => (a i).2) (fun i => (b i).2)
end

section Reachability

variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [DecidableEq I] (cin : A → C)

/- A move exchanges two complete subtrees with the same incoming colour.
The integer is the number of two-row exchanges. The top of a `TReach`
is a genuine subtree boundary; free whole-table reordering is handled
separately by `EdgeCertificate`. -/
mutual
  inductive TReach {L : Type u} {A : Type v} {C : Type w} {I : Type z}
      [DecidableEq I] (cin : A → C) : (t : Tree L) → (I → TConfig A t) →
      (I → TConfig A t) → ℕ → Prop where
    | refl {t} (a) : TReach cin t a a 0
    | swap {t} (a) (i j : I) (h : cin (root (a i)) = cin (root (a j))) :
        TReach cin t a (fun k => a (Equiv.swap i j k)) 1
    | descend {l : L} {f : Forest L} (c : I → A)
        {a b : I → FConfig A f} {k : ℕ} (h : FReach cin f a b k) :
        TReach cin (.node l f) (fun i => (c i, a i)) (fun i => (c i, b i)) k
    | trans {t} {a b c} {k m : ℕ} (h₁ : TReach cin t a b k)
        (h₂ : TReach cin t b c m) : TReach cin t a c (k + m)
  inductive FReach {L : Type u} {A : Type v} {C : Type w} {I : Type z}
      [DecidableEq I] (cin : A → C) : (f : Forest L) → (I → FConfig A f) →
      (I → FConfig A f) → ℕ → Prop where
    | nil (a b : I → FConfig A (.nil : Forest L)) : FReach cin .nil a b 0
    | cons {t : Tree L} {f : Forest L}
        {a b : I → TConfig A t} {c d : I → FConfig A f} {k m : ℕ}
        (h₁ : TReach cin t a b k) (h₂ : FReach cin f c d m) :
        FReach cin (.cons t f) (fun i => (a i, c i)) (fun i => (b i, d i)) (k + m)
end

/-- A free initial row reordering, followed only by exchanges below the root.
All remaining moves are precisely exchanges across interior edges. -/
def EdgeCertificate : (t : Tree L) → (I → TConfig A t) →
    (I → TConfig A t) → ℕ → Prop
  | .node _ f, a, b, k => ∃ σ : Equiv.Perm I,
      (∀ i, (a (σ i)).1 = (b i).1) ∧
      FReach cin f (fun i => (a (σ i)).2) (fun i => (b i).2) k

end Reachability

/-- A local group-flow table has an incoming sum, its child-edge sums,
and the labels of the pendant taxa attached directly to this vertex. -/
@[ext] structure FlowCell (G : Type v) where
  incoming : G
  outgoing : List G
  leaves : List G

def flowAllowed {G : Type v} [AddCommMonoid G] (p : ℕ) (c : FlowCell G) : Prop :=
  c.leaves.length = p ∧ c.incoming = c.leaves.sum + c.outgoing.sum

abbrev FlowValid {G : Type v} [AddCommMonoid G] (t : Tree ℕ)
    (x : TConfig (FlowCell G) t) : Prop :=
  ValidT FlowCell.incoming FlowCell.outgoing flowAllowed t x

mutual
  def leafDataT {G : Type v} : (t : Tree ℕ) → TConfig (FlowCell G) t → TConfig (List G) t
    | .node _ f, x => (x.1.leaves, leafDataF f x.2)
  def leafDataF {G : Type v} : (f : Forest ℕ) → FConfig (FlowCell G) f → FConfig (List G) f
    | .nil, _ => PUnit.unit
    | .cons t f, x => (leafDataT t x.1, leafDataF f x.2)
end

mutual
  def CompleteT {G : Type v} [AddCommMonoid G] :
      (t : Tree ℕ) → TConfig (List G) t → TConfig (FlowCell G) t
    | .node _ f, x =>
        let y := CompleteF f x.2
        let b := colors FlowCell.incoming f y
        (⟨x.1.sum + b.sum, b, x.1⟩, y)
  def CompleteF {G : Type v} [AddCommMonoid G] :
      (f : Forest ℕ) → FConfig (List G) f → FConfig (FlowCell G) f
    | .nil, _ => PUnit.unit
    | .cons t f, x => (CompleteT t x.1, CompleteF f x.2)
end

mutual
  def LeafSizesT {G : Type v} : (t : Tree ℕ) → TConfig (List G) t → Prop
    | .node p f, x => x.1.length = p ∧ LeafSizesF f x.2
  def LeafSizesF {G : Type v} : (f : Forest ℕ) → FConfig (List G) f → Prop
    | .nil, _ => True
    | .cons t f, x => LeafSizesT t x.1 ∧ LeafSizesF f x.2
end

mutual
  def leafSumT {G : Type v} [AddCommMonoid G] : (t : Tree ℕ) → TConfig (List G) t → G
    | .node _ f, x => x.1.sum + leafSumF f x.2
  def leafSumF {G : Type v} [AddCommMonoid G] : (f : Forest ℕ) → FConfig (List G) f → G
    | .nil, _ => 0
    | .cons t f, x => leafSumT t x.1 + leafSumF f x.2
end

end CompatibleEdgesChallenge

-- BEGIN SOURCE MODULE Rows

namespace CompatibleEdgesChallenge

section RowEquivalence
variable {I : Type z} {A : Type v} {a b c : I → A}

theorem sameRows_refl (a : I → A) : SameRows a a :=
  ⟨Equiv.refl I, fun _ => rfl⟩

theorem sameRows_symm (h : SameRows a b) : SameRows b a := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ.symm, fun i => by simpa using (hσ (σ.symm i)).symm⟩

theorem sameRows_trans (h₁ : SameRows a b) (h₂ : SameRows b c) : SameRows a c := by
  rcases h₁ with ⟨σ, hσ⟩
  rcases h₂ with ⟨τ, hτ⟩
  exact ⟨τ.trans σ, fun i => (hσ (τ i)).trans (hτ i)⟩

theorem sameRows_reindex (a : I → A) (σ : Equiv.Perm I) :
    SameRows a (fun i => a (σ i)) := ⟨σ, fun _ => rfl⟩

/-- `SameRows` is exactly equality of all cell multiplicities. -/
theorem sameRows_iff_counts [Fintype I] [DecidableEq A] :
    SameRows a b ↔ ∀ x : A,
      Fintype.card {i : I // a i = x} = Fintype.card {i : I // b i = x} := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩ x
    let e : {i : I // b i = x} ≃ {i : I // a i = x} :=
      { toFun := fun i => ⟨σ i.1, (hσ i.1).trans i.2⟩
        invFun := fun i => ⟨σ.symm i.1, by
          calc
            b (σ.symm i.1) = a (σ (σ.symm i.1)) := (hσ (σ.symm i.1)).symm
            _ = a i.1 := by rw [σ.apply_symm_apply]
            _ = x := i.2⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    exact (Fintype.card_congr e).symm
  · intro h
    let e : ∀ x : A, {i : I // b i = x} ≃ {i : I // a i = x} :=
      fun x => Fintype.equivOfCardEq (h x).symm
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
end RowEquivalence

section Margins
variable {L : Type u} {A : Type v} {I : Type z}

mutual
  theorem marginsT_refl (t : Tree L) (a : I → TConfig A t) : MarginsT t a a := by
    cases t with
    | node l f => exact ⟨sameRows_refl _, marginsF_refl f _⟩
  theorem marginsF_refl (f : Forest L) (a : I → FConfig A f) : MarginsF f a a := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_refl t _, marginsF_refl f _⟩
end

mutual
  theorem marginsT_symm (t : Tree L) {a b : I → TConfig A t}
      (h : MarginsT t a b) : MarginsT t b a := by
    cases t with
    | node l f => exact ⟨sameRows_symm h.1, marginsF_symm f h.2⟩
  theorem marginsF_symm (f : Forest L) {a b : I → FConfig A f}
      (h : MarginsF f a b) : MarginsF f b a := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_symm t h.1, marginsF_symm f h.2⟩
end

mutual
  theorem marginsT_trans (t : Tree L) {a b c : I → TConfig A t}
      (h₁ : MarginsT t a b) (h₂ : MarginsT t b c) : MarginsT t a c := by
    cases t with
    | node l f => exact ⟨sameRows_trans h₁.1 h₂.1, marginsF_trans f h₁.2 h₂.2⟩
  theorem marginsF_trans (f : Forest L) {a b c : I → FConfig A f}
      (h₁ : MarginsF f a b) (h₂ : MarginsF f b c) : MarginsF f a c := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_trans t h₁.1 h₂.1, marginsF_trans f h₁.2 h₂.2⟩
end

mutual
  theorem marginsT_reindex (t : Tree L) (a : I → TConfig A t) (σ : Equiv.Perm I) :
      MarginsT t a (fun i => a (σ i)) := by
    cases t with
    | node l f => exact ⟨sameRows_reindex _ σ, marginsF_reindex f _ σ⟩
  theorem marginsF_reindex (f : Forest L) (a : I → FConfig A f) (σ : Equiv.Perm I) :
      MarginsF f a (fun i => a (σ i)) := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨marginsT_reindex t _ σ, marginsF_reindex f _ σ⟩
end

end Margins

section ColoredPermutations
variable {I : Type z} {C : Type w} [DecidableEq I]

theorem swap_preserves_color (c : I → C) {x y : I} (h : c x = c y) (i : I) :
    c (Equiv.swap x y i) = c i := by
  by_cases hx : i = x
  · subst i; simp [h]
  by_cases hy : i = y
  · subst i; simp [h]
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

def swapProduct (l : List (I × I)) : Equiv.Perm I :=
  (l.map (fun p => Equiv.swap p.1 p.2)).prod

/-- A colour-preserving permutation uses at most support-size minus one
colour-preserving transpositions. Identity and empty row sets are included. -/
theorem colored_factorization [Fintype I] (c : I → C) (σ : Equiv.Perm I)
    (hc : ∀ i, c (σ i) = c i) :
    ∃ l : List (I × I), swapProduct l = σ ∧
      (∀ p ∈ l, p.1 ≠ p.2 ∧ c p.1 = c p.2) ∧
      l.length ≤ σ.support.card - 1 := by
  classical
  by_cases hσ : σ = 1
  · subst σ
    exact ⟨[], by simp [swapProduct], by simp, by simp⟩
  have hm : ∃ x, σ x ≠ x := by
    by_contra h
    push_neg at h
    apply hσ
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hm
  let τ : Equiv.Perm I := Equiv.swap x (σ x) * σ
  have hxy : c x = c (σ x) := (hc x).symm
  have hτc : ∀ i, c (τ i) = c i := by
    intro i
    exact (swap_preserves_color c hxy (σ i)).trans (hc i)
  have hsmall : τ.support.card < σ.support.card :=
    Equiv.Perm.card_support_swap_mul hx
  obtain ⟨l, hprod, hcol, hlen⟩ := colored_factorization c τ hτc
  refine ⟨(x, σ x) :: l, ?_, ?_, ?_⟩
  · simp only [swapProduct, List.map_cons, List.prod_cons] at hprod ⊢
    rw [hprod]
    dsimp [τ]
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  · intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst p; exact ⟨hx.symm, hxy⟩
    · exact hcol p h
  · have htwo : 2 ≤ σ.support.card := Equiv.Perm.two_le_card_support_of_ne_one hσ
    by_cases ht : τ = 1
    · have hz : τ.support.card = 0 := by simp [ht]
      simp only [List.length_cons]
      omega
    · have htTwo : 2 ≤ τ.support.card := Equiv.Perm.two_le_card_support_of_ne_one ht
      simp only [List.length_cons]
      omega
termination_by σ.support.card
decreasing_by exact hsmall

theorem colored_factorization_card [Fintype I] (c : I → C) (σ : Equiv.Perm I)
    (hc : ∀ i, c (σ i) = c i) :
    ∃ l : List (I × I), swapProduct l = σ ∧
      (∀ p ∈ l, p.1 ≠ p.2 ∧ c p.1 = c p.2) ∧
      l.length ≤ Fintype.card I - 1 := by
  obtain ⟨l, hl, hc', hlen⟩ := colored_factorization c σ hc
  refine ⟨l, hl, hc', hlen.trans ?_⟩
  exact Nat.sub_le_sub_right (Finset.card_le_univ _) 1

end ColoredPermutations

end CompatibleEdgesChallenge

-- BEGIN SOURCE MODULE Moves

namespace CompatibleEdgesChallenge

variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [DecidableEq I] (cin : A → C)

mutual
  theorem reachT_margins {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) : MarginsT t a b := by
    refine TReach.rec
      (motive_1 := fun t a b _ _ => MarginsT t a b)
      (motive_2 := fun f a b _ _ => MarginsF f a b)
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a
      exact marginsT_refl _ _
    · intro t a i j hc
      exact marginsT_reindex _ _ (Equiv.swap i j)
    · intro l f c a b k h ih
      exact ⟨sameRows_refl c, ih⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂
      exact marginsT_trans _ ih₁ ih₂
    · intro a b
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂
      exact ⟨ih₁, ih₂⟩
  theorem reachF_margins {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) : MarginsF f a b := by
    refine FReach.rec
      (motive_1 := fun t a b _ _ => MarginsT t a b)
      (motive_2 := fun f a b _ _ => MarginsF f a b)
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a
      exact marginsT_refl _ _
    · intro t a i j hc
      exact marginsT_reindex _ _ (Equiv.swap i j)
    · intro l f c a b k h ih
      exact ⟨sameRows_refl c, ih⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂
      exact marginsT_trans _ ih₁ ih₂
    · intro a b
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂
      exact ⟨ih₁, ih₂⟩
end

mutual
  theorem reachT_boundary {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) : ∀ i, cin (root (a i)) = cin (root (b i)) := by
    refine TReach.rec
      (motive_1 := fun t a b _ _ => ∀ i, cin (root (a i)) = cin (root (b i)))
      (motive_2 := fun f a b _ _ => ∀ i, colors cin f (a i) = colors cin f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a i
      rfl
    · intro t a i j hc r
      exact (swap_preserves_color (fun s => cin (root (a s))) hc r).symm
    · intro l f c a b k h ih i
      rfl
    · intro t a b c k m h₁ h₂ ih₁ ih₂ i
      exact (ih₁ i).trans (ih₂ i)
    · intro a b i
      rfl
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ i
      exact congrArg₂ List.cons (ih₁ i) (ih₂ i)
  theorem reachF_boundary {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) : ∀ i, colors cin f (a i) = colors cin f (b i) := by
    refine FReach.rec
      (motive_1 := fun t a b _ _ => ∀ i, cin (root (a i)) = cin (root (b i)))
      (motive_2 := fun f a b _ _ => ∀ i, colors cin f (a i) = colors cin f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h
    · intro t a i
      rfl
    · intro t a i j hc r
      exact (swap_preserves_color (fun s => cin (root (a s))) hc r).symm
    · intro l f c a b k h ih i
      rfl
    · intro t a b c k m h₁ h₂ ih₁ ih₂ i
      exact (ih₁ i).trans (ih₂ i)
    · intro a b i
      rfl
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ i
      exact congrArg₂ List.cons (ih₁ i) (ih₂ i)
end

variable (cout : A → List C) (allowed : L → A → Prop)

mutual
  theorem reachT_valid {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
      (h : TReach cin t a b k) (ha : ∀ i, ValidT cin cout allowed t (a i)) :
      ∀ i, ValidT cin cout allowed t (b i) := by
    refine TReach.rec
      (motive_1 := fun t a b _ _ => (∀ i, ValidT cin cout allowed t (a i)) → ∀ i, ValidT cin cout allowed t (b i))
      (motive_2 := fun f a b _ _ => (∀ i, ValidF cin cout allowed f (a i)) → ∀ i, ValidF cin cout allowed f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h ha
    · intro t a ha
      exact ha
    · intro t a i j hc ha r
      exact ha (Equiv.swap i j r)
    · intro l f c a b k h ih ha i
      exact ⟨(ha i).1, ih (fun j => (ha j).2.1) i,
        (reachF_boundary cin h i).symm.trans (ha i).2.2⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂ ha
      exact ih₂ (ih₁ ha)
    · intro a b ha i
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ ha i
      exact ⟨ih₁ (fun j => (ha j).1) i, ih₂ (fun j => (ha j).2) i⟩
  theorem reachF_valid {f : Forest L} {a b : I → FConfig A f} {k : ℕ}
      (h : FReach cin f a b k) (ha : ∀ i, ValidF cin cout allowed f (a i)) :
      ∀ i, ValidF cin cout allowed f (b i) := by
    refine FReach.rec
      (motive_1 := fun t a b _ _ => (∀ i, ValidT cin cout allowed t (a i)) → ∀ i, ValidT cin cout allowed t (b i))
      (motive_2 := fun f a b _ _ => (∀ i, ValidF cin cout allowed f (a i)) → ∀ i, ValidF cin cout allowed f (b i))
      ?_ ?_ ?_ ?_ ?_ ?_ h ha
    · intro t a ha
      exact ha
    · intro t a i j hc ha r
      exact ha (Equiv.swap i j r)
    · intro l f c a b k h ih ha i
      exact ⟨(ha i).1, ih (fun j => (ha j).2.1) i,
        (reachF_boundary cin h i).symm.trans (ha i).2.2⟩
    · intro t a b c k m h₁ h₂ ih₁ ih₂ ha
      exact ih₂ (ih₁ ha)
    · intro a b ha i
      trivial
    · intro t f a b c d k m h₁ h₂ ih₁ ih₂ ha i
      exact ⟨ih₁ (fun j => (ha j).1) i, ih₂ (fun j => (ha j).2) i⟩
end

theorem realize_swaps {t : Tree L} (a : I → TConfig A t) (l : List (I × I))
    (hc : ∀ p ∈ l, cin (root (a p.1)) = cin (root (a p.2))) :
    TReach cin t a (fun i => a (swapProduct l i)) l.length := by
  induction l generalizing a with
  | nil => simpa [swapProduct] using TReach.refl (cin := cin) a
  | cons p l ih =>
    have hp := hc p (by simp)
    let b : I → TConfig A t := fun i => a (Equiv.swap p.1 p.2 i)
    have hcol : ∀ i, cin (root (b i)) = cin (root (a i)) :=
      swap_preserves_color (fun i => cin (root (a i))) hp
    have hl : ∀ q ∈ l, cin (root (b q.1)) = cin (root (b q.2)) := by
      intro q hq
      exact (hcol q.1).trans ((hc q (by simp [hq])).trans (hcol q.2).symm)
    have h := TReach.trans (TReach.swap (cin := cin) a p.1 p.2 hp) (ih b hl)
    simpa [b, swapProduct, Equiv.Perm.mul_apply, Nat.add_comm] using h

theorem realize_permutation [Fintype I] {t : Tree L} (a : I → TConfig A t)
    (σ : Equiv.Perm I) (hc : ∀ i, cin (root (a (σ i))) = cin (root (a i))) :
    ∃ k ≤ Fintype.card I - 1, TReach cin t a (fun i => a (σ i)) k := by
  obtain ⟨l, hl, hcol, hlen⟩ := colored_factorization_card
    (fun i => cin (root (a i))) σ hc
  refine ⟨l.length, hlen, ?_⟩
  simpa only [hl] using realize_swaps cin a l (fun p hp => (hcol p hp).2)

end CompatibleEdgesChallenge

-- BEGIN SOURCE MODULE Connectivity

namespace CompatibleEdgesChallenge

variable {L : Type u} {A : Type v} {C : Type w} {I : Type z}
variable [Fintype I] [DecidableEq I]
variable (cin : A → C) (cout : A → List C) (allowed : L → A → Prop)

/- The simultaneous induction below aligns the local cell at a root and then
   aligns each child subtree. Its only boundary hypothesis is equality of
   actual incoming colours, supplied by the parent-edge matching equations. -/
mutual
  theorem connectT (t : Tree L) (a b : I → TConfig A t)
      (ha : ∀ i, ValidT cin cout allowed t (a i))
      (hb : ∀ i, ValidT cin cout allowed t (b i))
      (hm : MarginsT t a b)
      (hc : ∀ i, cin (root (a i)) = cin (root (b i))) :
      ∃ k ≤ tNodes t * (Fintype.card I - 1), TReach cin t a b k := by
    cases t with
    | node l f =>
      obtain ⟨σ, hσ⟩ := hm.1
      have hcin : ∀ i, cin (root (a (σ i))) = cin (root (a i)) := by
        intro i
        exact (congrArg cin (hσ i)).trans (hc i).symm
      obtain ⟨k₀, hk₀, hr₀⟩ := realize_permutation cin a σ hcin
      have hmf : MarginsF f (fun i => (a (σ i)).2) (fun i => (b i).2) :=
        marginsF_trans f (marginsF_symm f (marginsF_reindex f (fun i => (a i).2) σ)) hm.2
      have hcf : ∀ i, colors cin f (a (σ i)).2 = colors cin f (b i).2 := by
        intro i
        exact (ha (σ i)).2.2 |>.trans ((congrArg cout (hσ i)).trans (hb i).2.2.symm)
      obtain ⟨k₁, hk₁, hr₁⟩ := connectF f
        (fun i => (a (σ i)).2) (fun i => (b i).2)
        (fun i => (ha (σ i)).2.1) (fun i => (hb i).2.1) hmf hcf
      have he : (fun i => a (σ i)) = (fun i => ((b i).1, (a (σ i)).2)) := by
        funext i
        exact Prod.ext (hσ i) rfl
      have hd : TReach cin (.node l f) (fun i => a (σ i)) b k₁ := by
        rw [he]
        exact TReach.descend (cin := cin) (fun i => (b i).1) hr₁
      refine ⟨k₀ + k₁, ?_, TReach.trans hr₀ hd⟩
      simp only [tNodes]
      nlinarith
  theorem connectF (f : Forest L) (a b : I → FConfig A f)
      (ha : ∀ i, ValidF cin cout allowed f (a i))
      (hb : ∀ i, ValidF cin cout allowed f (b i))
      (hm : MarginsF f a b)
      (hc : ∀ i, colors cin f (a i) = colors cin f (b i)) :
      ∃ k ≤ fNodes f * (Fintype.card I - 1), FReach cin f a b k := by
    cases f with
    | nil => exact ⟨0, by simp [fNodes], FReach.nil (cin := cin) a b⟩
    | cons t f =>
      have hhead : ∀ i, cin (root (a i).1) = cin (root (b i).1) :=
        fun i => (List.cons.inj (hc i)).1
      have htail : ∀ i, colors cin f (a i).2 = colors cin f (b i).2 :=
        fun i => (List.cons.inj (hc i)).2
      obtain ⟨k₀, hk₀, hr₀⟩ := connectT t
        (fun i => (a i).1) (fun i => (b i).1)
        (fun i => (ha i).1) (fun i => (hb i).1) hm.1 hhead
      obtain ⟨k₁, hk₁, hr₁⟩ := connectF f
        (fun i => (a i).2) (fun i => (b i).2)
        (fun i => (ha i).2) (fun i => (hb i).2) hm.2 htail
      refine ⟨k₀ + k₁, ?_, FReach.cons hr₀ hr₁⟩
      simp only [fNodes]
      nlinarith
end

/-- Main finite certificate theorem. Equal vertex-cell marginals are equivalent
to a certificate with at most (number of non-root vertices) times (rows minus one)
two-row subtree swaps. The first whole-table reordering costs no edge move. -/
theorem tree_margin_iff_certificate (t : Tree L) (a b : I → TConfig A t)
    (ha : ∀ i, ValidT cin cout allowed t (a i))
    (hb : ∀ i, ValidT cin cout allowed t (b i)) :
    MarginsT t a b ↔ ∃ k ≤ (tNodes t - 1) * (Fintype.card I - 1),
      EdgeCertificate cin t a b k := by
  cases t with
  | node l f =>
    constructor
    · intro hm
      obtain ⟨σ, hσ⟩ := hm.1
      have hmf : MarginsF f (fun i => (a (σ i)).2) (fun i => (b i).2) :=
        marginsF_trans f (marginsF_symm f (marginsF_reindex f (fun i => (a i).2) σ)) hm.2
      have hcf : ∀ i, colors cin f (a (σ i)).2 = colors cin f (b i).2 := by
        intro i
        exact (ha (σ i)).2.2 |>.trans ((congrArg cout (hσ i)).trans (hb i).2.2.symm)
      obtain ⟨k, hk, hr⟩ := connectF cin cout allowed f
        (fun i => (a (σ i)).2) (fun i => (b i).2)
        (fun i => (ha (σ i)).2.1) (fun i => (hb i).2.1) hmf hcf
      exact ⟨k, by simpa [tNodes] using hk, σ, hσ, hr⟩
    · rintro ⟨k, _, σ, hσ, hr⟩
      exact ⟨⟨σ, hσ⟩,
        marginsF_trans f (marginsF_reindex f (fun i => (a i).2) σ) (reachF_margins cin hr)⟩

end CompatibleEdgesChallenge

-- BEGIN SOURCE MODULE Flows

namespace CompatibleEdgesChallenge

variable {G : Type v} [AddCommMonoid G]

mutual
  theorem leafData_completeT (t : Tree ℕ) (x : TConfig (List G) t) :
      leafDataT t (CompleteT t x) = x := by
    cases t with
    | node p f =>
      cases x with
      | mk l y =>
        simp only [CompleteT, leafDataT]
        rw [leafData_completeF f y]
  theorem leafData_completeF (f : Forest ℕ) (x : FConfig (List G) f) :
      leafDataF f (CompleteF f x) = x := by
    cases f with
    | nil => cases x; rfl
    | cons t f =>
      cases x with
      | mk y z =>
        simp only [CompleteF, leafDataF]
        rw [leafData_completeT t y, leafData_completeF f z]
end

mutual
  theorem complete_leafDataT (t : Tree ℕ) (x : TConfig (FlowCell G) t)
      (h : FlowValid t x) : CompleteT t (leafDataT t x) = x := by
    cases t with
    | node p f =>
      cases x with
      | mk c y =>
        have hf := complete_leafDataF f y h.2.1
        simp only [leafDataT, CompleteT]
        rw [hf]
        apply Prod.ext
        · apply FlowCell.ext
          · change c.leaves.sum + (colors FlowCell.incoming f y).sum = c.incoming
            rw [h.2.2]
            exact h.1.2.symm
          · exact h.2.2
          · rfl
        · rfl
  theorem complete_leafDataF (f : Forest ℕ) (x : FConfig (FlowCell G) f)
      (h : ValidF FlowCell.incoming FlowCell.outgoing flowAllowed f x) :
      CompleteF f (leafDataF f x) = x := by
    cases f with
    | nil => cases x; rfl
    | cons t f =>
      cases x with
      | mk y z =>
        simp only [leafDataF, CompleteF]
        rw [complete_leafDataT t y h.1, complete_leafDataF f z h.2]
end

mutual
  theorem complete_validT (t : Tree ℕ) (x : TConfig (List G) t)
      (h : LeafSizesT t x) : FlowValid t (CompleteT t x) := by
    cases t with
    | node p f =>
      exact ⟨⟨h.1, rfl⟩, complete_validF f x.2 h.2, rfl⟩
  theorem complete_validF (f : Forest ℕ) (x : FConfig (List G) f)
      (h : LeafSizesF f x) :
      ValidF FlowCell.incoming FlowCell.outgoing flowAllowed f (CompleteF f x) := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨complete_validT t x.1 h.1, complete_validF f x.2 h.2⟩
end

mutual
  theorem leafData_sizesT (t : Tree ℕ) (x : TConfig (FlowCell G) t)
      (h : FlowValid t x) : LeafSizesT t (leafDataT t x) := by
    cases t with
    | node p f => exact ⟨h.1.1, leafData_sizesF f x.2 h.2.1⟩
  theorem leafData_sizesF (f : Forest ℕ) (x : FConfig (FlowCell G) f)
      (h : ValidF FlowCell.incoming FlowCell.outgoing flowAllowed f x) :
      LeafSizesF f (leafDataF f x) := by
    cases f with
    | nil => trivial
    | cons t f => exact ⟨leafData_sizesT t x.1 h.1, leafData_sizesF f x.2 h.2⟩
end

mutual
  theorem complete_chargeT (t : Tree ℕ) (x : TConfig (List G) t) :
      (root (CompleteT t x)).incoming = leafSumT t x := by
    cases t with
    | node p f =>
      change x.1.sum + (colors FlowCell.incoming f (CompleteF f x.2)).sum =
        x.1.sum + leafSumF f x.2
      rw [complete_chargeF f x.2]
  theorem complete_chargeF (f : Forest ℕ) (x : FConfig (List G) f) :
      (colors FlowCell.incoming f (CompleteF f x)).sum = leafSumF f x := by
    cases f with
    | nil => rfl
    | cons t f =>
      change (root (CompleteT t x.1)).incoming +
        (colors FlowCell.incoming f (CompleteF f x.2)).sum =
        leafSumT t x.1 + leafSumF f x.2
      rw [complete_chargeT t x.1, complete_chargeF f x.2]
end

/-- Legal local flow configurations are uniquely determined by their actual
pendant taxon labels; completion and forgetting are inverse operations. -/
theorem flow_leaf_correspondence (t : Tree ℕ) :
    (∀ x : TConfig (List G) t, LeafSizesT t x →
      FlowValid t (CompleteT t x) ∧ leafDataT t (CompleteT t x) = x) ∧
    (∀ y : TConfig (FlowCell G) t, FlowValid t y →
      LeafSizesT t (leafDataT t y) ∧ CompleteT t (leafDataT t y) = y) := by
  constructor
  · intro x h; exact ⟨complete_validT t x h, leafData_completeT t x⟩
  · intro y h; exact ⟨leafData_sizesT t y h, complete_leafDataT t y h⟩

theorem flow_root_sum (t : Tree ℕ) (x : TConfig (FlowCell G) t) (h : FlowValid t x) :
    (root x).incoming = leafSumT t (leafDataT t x) := by
  have hc := complete_chargeT t (leafDataT t x)
  rw [complete_leafDataT t x h] at hc
  exact hc

theorem zero_root_iff_total (t : Tree ℕ) (x : TConfig (FlowCell G) t) (h : FlowValid t x) :
    (root x).incoming = 0 ↔ leafSumT t (leafDataT t x) = 0 := by
  rw [flow_root_sum t x h]

/-- Specialization to actual zero-sum Fourier flow tables, with arbitrary
number of rows and arbitrary vertex arity. -/
theorem flow_fiber_certificate {I : Type z} [Fintype I] [DecidableEq I]
    (t : Tree ℕ) (a b : I → TConfig (FlowCell G) t)
    (ha : ∀ i, FlowValid t (a i)) (hb : ∀ i, FlowValid t (b i))
    (_hza : ∀ i, (root (a i)).incoming = 0)
    (_hzb : ∀ i, (root (b i)).incoming = 0) :
    MarginsT t a b ↔ ∃ k ≤ (tNodes t - 1) * (Fintype.card I - 1),
      EdgeCertificate FlowCell.incoming t a b k :=
  tree_margin_iff_certificate FlowCell.incoming FlowCell.outgoing flowAllowed t a b ha hb

end CompatibleEdgesChallenge

-- BEGIN SOURCE MODULE Main

namespace CompatibleEdgesChallenge

/-- All stated quantities are preserved along the actual counted two-row
subtree exchanges. The starting validity hypothesis consists only of local
admissibility and edge-colour matching equations. -/
theorem exchange_sound {L : Type u} {A : Type v} {C : Type w} {I : Type z}
    [DecidableEq I] (cin : A → C) (cout : A → List C) (allowed : L → A → Prop)
    {t : Tree L} {a b : I → TConfig A t} {k : ℕ}
    (h : TReach cin t a b k) (ha : ∀ i, ValidT cin cout allowed t (a i)) :
    MarginsT t a b ∧ (∀ i, cin (root (a i)) = cin (root (b i))) ∧
      ∀ i, ValidT cin cout allowed t (b i) :=
  ⟨reachT_margins cin h, reachT_boundary cin h, reachT_valid cin cout allowed h ha⟩

end CompatibleEdgesChallenge
