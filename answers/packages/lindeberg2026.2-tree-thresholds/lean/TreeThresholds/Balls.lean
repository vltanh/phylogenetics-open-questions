module

public import TreeThresholds.Hierarchy

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} {d : X → X → ℕ} {h t : ℕ} {x y z : X}

variable {c a b : Finset X}

def IsBall (d : X → X → ℕ) (c : Finset X) :=
  ∃ x t, ∀ y, y ∈ c ↔ d x y ≤ t

def width (d : X → X → ℕ) (c : Finset X) := c.sup (fun x => c.sup (d x))

lemma width_le : width d c ≤ t ↔ ∀ x ∈ c, ∀ y ∈ c, d x y ≤ t :=
  ⟨fun hd _ hx _ hy => le_trans (le_sup_of_le hx (le_sup hy)) hd,
    fun ha => Finset.sup_le (fun x hx => Finset.sup_le (ha x hx))⟩

lemma ball_pair (hd : Ultrametric d h) (bc : ∀ z, z ∈ c ↔ d x z ≤ t)
    {u v : X} (hu : u ∈ c) (hv : v ∈ c) : d u v ≤ t :=
  within hd ((hd.2.1 u x).le.trans ((bc _).mp hu)) ((bc _).mp hv)

lemma ball_nest (hd : Ultrametric d h) {t' : ℕ} (ba : ∀ w, w ∈ a ↔ d x w ≤ t)
    (bb : ∀ w, w ∈ b ↔ d y w ≤ t') (ha : z ∈ a) (hb : z ∈ b) (ht : t ≤ t') : a ⊆ b := by
  intro w hw
  exact (bb _).mpr (within hd ((bb _).mp hb) ((ball_pair hd ba ha hw).trans ht))

lemma width_grows (hd : Ultrametric d h) (ba : IsBall d a) (hab : a ⊂ b) :
    width d a < width d b := by
  obtain ⟨x,t,ba⟩ := ba
  obtain ⟨y,hy,hy'⟩ := (ssubset_iff_of_subset hab.1).mp hab
  have hx := (ba x).mpr ((hd.1 x).le.trans (Nat.zero_le _))
  have smaller : width d a ≤ t := width_le.mpr fun _ hu _ hv => ball_pair hd ba hu hv
  have larger : d x y ≤ width d b := width_le.mp le_rfl _ (hab.1 hx) _ hy
  exact lt_of_le_of_lt smaller (lt_of_lt_of_le (lt_of_not_ge (mt (ba y).mpr hy')) larger)

variable [Fintype X] [DecidableEq X] [Nonempty X]

lemma ball_tree (hd : Ultrametric d h) : ∃ T : RankedTree X, Encodes T d ∧ T.rank univ ≤ h := by
  classical
  let family := (univ : Finset (Finset X)).filter (IsBall d)
  have mem (c : Finset X) : c ∈ family ↔ IsBall d c := by simp [family]
  have all : univ ∈ family := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (mem _).mpr ⟨x,h,fun y => ⟨fun _ => bounded hd x y,fun _ => mem_univ y⟩⟩
  have ne (c : Finset X) (hc : c ∈ family) : c.Nonempty := by
    obtain ⟨x,t,k⟩ := (mem _).mp hc
    exact ⟨x,(k _).mpr ((hd.1 x).le.trans (Nat.zero_le _))⟩
  have single (x : X) : {x} ∈ family ∧ width d {x} = 0 := by
    refine ⟨(mem _).mpr ⟨x,0,fun y => ?_⟩,?_⟩
    · rw [mem_singleton,zero hd,eq_comm]
    simp [width,hd.1]
  have lam (a : Finset X) (ha : a ∈ family) (b : Finset X) (hb : b ∈ family) :
      a ⊆ b ∨ b ⊆ a ∨ Disjoint a b := by
    by_cases h : Disjoint a b
    · exact .inr (.inr h)
    obtain ⟨x,t,ba⟩ := (mem _).mp ha
    obtain ⟨y,u,bb⟩ := (mem _).mp hb
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
    rcases le_total t u with ht|hu
    · exact .inl (ball_nest hd ba bb hz hz' ht)
    exact .inr (.inl (ball_nest hd bb ba hz' hz hu))
  let tree : RankedTree X := ⟨family,width d,all,ne,single,lam,
    fun a ha _ _ => width_grows hd ((mem a).mp ha)⟩
  refine ⟨tree,?_,width_le.mpr fun _ _ _ _ => bounded hd _ _⟩
  intro x y t
  constructor
  · intro hxy
    let c := univ.filter (fun z => d x z ≤ t)
    have bc (z : X) : z ∈ c ↔ d x z ≤ t := by simp [c]
    exact ⟨c,(mem _).mpr ⟨x,t,bc⟩,(bc _).mpr ((hd.1 x).le.trans (Nat.zero_le _)),
      (bc _).mpr hxy,width_le.mpr fun _ hu _ hv => ball_pair hd bc hu hv⟩
  rintro ⟨c,_,hx,hy,ht⟩
  exact width_le.mp ht _ hx _ hy

/-- `thm:threshold` Realizability at an arbitrary rank bound. -/
theorem tree_equivalent_to_distances (i : Input X) (h : Nat) :
    (∃ t : RankedTree X, SatisfiesTree i t ∧ t.rank univ ≤ h) ↔
      ∃ d, Ultrametric d h ∧ SatisfiesDistance i d := by
  constructor
  · rintro ⟨t,hs,ht⟩
    obtain ⟨d,k⟩ := from_tree t
    exact ⟨d,k.ultra ht,(lca_comparisons _ _ i k).mp hs⟩
  rintro ⟨d,hd,hs⟩
  obtain ⟨t,k,ht⟩ := ball_tree hd
  exact ⟨t,(lca_comparisons _ _ i k).mpr hs,ht⟩

def small (T : RankedTree X) : RankedTree X where
  clusters := T.clusters
  rank c := c.card - 1
  hasRoot := T.hasRoot
  nonempty := T.nonempty
  singletonLeaf x := ⟨(T.singletonLeaf x).1,by simp⟩
  laminar := T.laminar
  rankStrictlyIncreases a ha b _ hab := by
    have := card_lt_card hab
    have := card_pos.mpr (T.nonempty a ha)
    omega

/-- `thm:threshold` A bound determined by the leaf set. -/
theorem nonrecursive_tree_criterion (i : Input X) :
    (∃ t : RankedTree X, SatisfiesTree i t) ↔
      ∃ e, ThresholdLaws e (Fintype.card X - 1) ∧ ThresholdConstraints i e := by
  rw [thresholds_equivalent_to_distances,←tree_equivalent_to_distances]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨small t,ht,by simp [small]⟩
  rintro ⟨t,ht,_⟩
  exact ⟨t,ht⟩

end TreeThresholdsDraft.Proof
