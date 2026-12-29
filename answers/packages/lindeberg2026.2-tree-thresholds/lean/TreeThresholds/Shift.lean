module

public import TreeThresholds.Saturate
public import TreeThresholds.Balls

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

variable {X : Type*} {d : X → X → ℕ} {h k : ℕ} {f : ℕ → ℕ}

lemma relabel (hf : Monotone f) (d : X → X → ℕ) (p : Label X) :
    DistanceOfLabel (fun x y => f (d x y)) p = f (DistanceOfLabel d p) := by
  refine le_antisymm (diameter_le.mpr ?_) ?_
  · exact fun _ a _ b => hf (pairs_le d a b)
  obtain ⟨x,hx,y,hy,hxy⟩ := diameter_attained d p
  rw [hxy]
  exact pairs_le (fun x y => f (d x y)) hx hy

lemma relabel_weak (hf : Monotone f) {p q : Label X} (k : WeakDistance d p q) :
    WeakDistance (fun x y => f (d x y)) p q := by
  unfold WeakDistance
  rw [relabel hf,relabel hf]
  exact ⟨hf k.1,fun _ a _ b => hf (k.2 _ a _ b)⟩

lemma relabel_ultra (hd : Ultrametric d h) (hf : Monotone f) (hz : f 0 = 0)
    (hb : ∀ x y, x ≠ y → 0 < f (d x y) ∧ f (d x y) ≤ k) :
    Ultrametric (fun x y => f (d x y)) k := by
  refine ⟨fun x => (congrArg f (hd.1 x)).trans hz,fun x y => congrArg f (hd.2.1 x y),hb,?_⟩
  intro x y z
  exact (hf (hd.2.2.2 x y z)).trans hf.map_max.le

variable [DecidableEq X] {i : Input X}

lemma relabel_constraints (hs : SatisfiesDistance i d) (hf : Monotone f)
    (strict : ∀ x y a b, d x y < d a b → f (d x y) < f (d a b)) :
    SatisfiesDistance i (fun x y => f (d x y)) := by
  refine ⟨?_,?_,?_⟩
  · intro p q r
    obtain ⟨hp,he,hl⟩ := hs.1 _ _ r
    refine ⟨relabel_weak hf hp,?_,?_⟩
    · rw [relabel hf,relabel hf]
      exact fun k => congrArg f (he k)
    intro k
    obtain ⟨x,_,y,_,hxy⟩ := diameter_attained d p
    obtain ⟨a,_,b,_,hab⟩ := diameter_attained d q
    rw [relabel hf,relabel hf,hxy,hab]
    exact strict _ _ _ _ (hxy ▸ hab ▸ hl k)
  · intro p q r x a y b
    have hxy := max_lt_iff.mp (hs.2.1 _ _ r _ a _ b)
    obtain ⟨u,_,v,_,huv⟩ := diameter_attained d p
    obtain ⟨s,_,t,_,hst⟩ := diameter_attained d q
    rw [relabel hf,relabel hf,huv,hst]
    exact max_lt (strict _ _ _ _ (huv ▸ hxy.1)) (strict _ _ _ _ (hst ▸ hxy.2))
  intro p q r
  exact (hs.2.2 _ _ r).imp (relabel_weak hf) (relabel_weak hf)

def raise (k v : ℕ) := if v = 0 then 0 else v+k

lemma upward (hd : Ultrametric d h) (hs : SatisfiesDistance i d) (k : ℕ) :
    Ultrametric (fun x y => raise k (d x y)) (h+k) ∧
    SatisfiesDistance i (fun x y => raise k (d x y)) := by
  have hm : Monotone (raise k) := by
    intro x y hxy
    unfold raise
    split_ifs <;> omega
  refine ⟨relabel_ultra hd hm (by simp [raise]) ?_,relabel_constraints hs hm ?_⟩
  · intro x y hxy
    have := hd.2.2.1 _ _ hxy
    unfold raise
    split_ifs <;> omega
  intro x y a b hxy
  unfold raise
  split_ifs <;> omega

lemma downward (hd : Ultrametric d h) (hs : SatisfiesDistance i d) (k : ℕ)
    (hl : ∀ x y, x ≠ y → k < d x y) :
    Ultrametric (fun x y => d x y - k) (h-k) ∧ SatisfiesDistance i (fun x y => d x y - k) := by
  have hm : Monotone (fun v => v-k) := by intro x y hxy;dsimp;omega
  refine ⟨relabel_ultra hd hm (by simp) ?_,relabel_constraints hs hm ?_⟩
  · intro x y hxy
    have := hd.2.2.1 _ _ hxy
    have := hl x y hxy
    omega
  intro x y a b hxy
  have hab : a ≠ b := by
    rintro rfl
    have := hd.1 a
    omega
  have := hl a b hab
  omega

lemma lift_bound (hd : Ultrametric d h) (hs : SatisfiesDistance i d) {v : X → X → ℕ}
    (hg : Greatest i k v) (hk : h ≤ k) (x y : X) (hne : x ≠ y) :
    d x y + (k-h) ≤ v x y := by
  obtain ⟨hu,hv⟩ := upward hd hs (k-h)
  rw [Nat.add_sub_of_le hk] at hu
  have ht := hg.2.2 _ hu hv x y
  exact by simpa [raise,(hd.2.2.1 _ _ hne).1.ne'] using ht

/-- `thm:minheight` Greatest distances at each feasible bound are translates. -/
theorem lower_greatest (i : Input X) (h k : ℕ) (d : X → X → ℕ) (hg : Greatest i h d)
    (lower : ∀ x y, x ≠ y → k < d x y) (hk : k ≤ h) :
    Greatest i (h-k) (fun x y => d x y - k) := by
  obtain ⟨hd,hs⟩ := downward hg.1 hg.2.1 _ lower
  refine ⟨hd,hs,?_⟩
  intro e he hc x y
  by_cases hxy : x = y
  · subst y
    exact (he.1 x).le.trans (Nat.zero_le _)
  have lb := lift_bound he hc hg (Nat.sub_le _ _) x y hxy
  rw [Nat.sub_sub_self hk] at lb
  exact Nat.le_sub_of_add_le lb

variable [Fintype X] [Nonempty X]

/-- `thm:minheight` Uniform translation yields an optimal height. -/
theorem minimum_height_from_greatest (i : Input X) (h m : Nat)
    (d : X → X → Nat) (hg : Greatest i h d)
    (lower : ∀ x y, x ≠ y → m ≤ d x y)
    (attained : ∃ x y, x ≠ y ∧ d x y = m) :
    Greatest i (h + 1 - m) (fun x y => d x y - (m - 1)) ∧
      ∀ t : RankedTree X, SatisfiesTree i t → h + 1 - m ≤ t.rank univ := by
  obtain ⟨a,b,hab,heq⟩ := attained
  have hr := hg.1.2.2.1 a b hab
  constructor
  · rw [show h+1-m = h-(m-1) by omega]
    exact lower_greatest i h (m-1) d hg (fun x y k => by have := lower _ _ k; omega) (by omega)
  intro t ht
  by_cases hh : t.rank univ ≤ h
  · obtain ⟨e,he,hc⟩ := (tree_equivalent_to_distances i (t.rank univ)).mp ⟨t,ht,le_rfl⟩
    have := lift_bound he hc hg hh a b hab
    have := he.2.2.1 _ _ hab
    omega
  omega

/-- `thm:threshold` Feasibility by a finite test depending only on the input. -/
theorem tree_by_saturation (i : Input X) :
    (∃ t : RankedTree X, SatisfiesTree i t) ↔ Safe i (Saturated i (Fintype.card X - 1)) := by
  exact (nonrecursive_tree_criterion i).trans (saturation_decides i _).symm

end TreeThresholdsDraft.Proof
