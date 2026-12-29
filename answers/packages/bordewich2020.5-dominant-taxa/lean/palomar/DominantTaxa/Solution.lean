module

public import DominantTaxa.Anchors

@[expose] public section
namespace DominantTaxaChallenge

open Finset DominantTaxa

section

theorem factor_iff {P : Table} {X : Finset ℕ} {k : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C)) :
    feasible k P X ↔ ∀ U, Good P X U → 2 ≤ U.card → feasible k P (Reps P X U r) := by
  exact DominantTaxa.factor_iff hx hd hr

theorem small_obstruction {P : Table} {X : Finset ℕ} {k w : ℕ} {r : Finset ℕ → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w)
    (hno : ¬ feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬ feasible k P Y := by
  exact DominantTaxa.small_obstruction hx hd hr hw hno

theorem unbounded_at_one (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Table) (X : Finset ℕ), X.card = n ∧ Dense P X ∧
      feasible 1 P X ∧ ¬ feasible 0 P X ∧
      ∀ C, SN P X C → C = X ∨ C.card = 1 := by
  exact DominantTaxa.unbounded_at_one n hn

theorem three_taxa {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) :
    feasible k P X ↔ (outgroups P X).card ≤ k + 1 := by
  exact DominantTaxa.three_taxa hx hd

theorem outgroup_bound {P : Table} {X : Finset ℕ} {k : ℕ}
    (hx : X.card = 3) (hd : Dense P X) (h : feasible k P X) :
    (outgroups P X).card ≤ k+1 := by
  exact DominantTaxa.outgroup_bound hx hd h

theorem factor_step {k x : ℕ} {P : Table} {X C : Nodes}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    feasible k P X ↔ feasible k P C ∧ feasible k P (quotientSet X C x) := by
  exact DominantTaxa.factor_step h g p

theorem greedy_width {P : Table} {X C : Nodes} {w x : ℕ}
    (h : Dense P X) (g : SN P X C) (p : Represents P X C x) :
    Width P w X ↔ Width P w C ∧ Width P w (quotientSet X C x) := by
  exact DominantTaxa.greedy_width h g p

theorem recursive_obstruction {P : Table} {X : Nodes} {k w : ℕ}
    (h : Dense P X) (p : Width P w X) (n : ¬feasible k P X) :
    ∃ Y ⊆ X, Y.card ≤ w ∧ ¬feasible k P Y := by
  exact DominantTaxa.recursive_obstruction h p n

theorem static_width {P : Table} {X : Nodes} {w : ℕ} {r : Nodes → ℕ}
    (hx : 2 ≤ X.card) (hd : Dense P X)
    (hr : ∀ C, Good P X C → Represents P X C (r C))
    (hw : ∀ U, Good P X U → (Reps P X U r).card ≤ w) :
    Width P w X := by
  exact DominantTaxa.static_width hx hd hr hw

theorem irreducible_width {P : Table} {X : Nodes} {w : ℕ}
    (t : ∀ C, SN P X C → C = X ∨ C.card = 1) (g : Width P w X) : X.card ≤ w := by
  exact DominantTaxa.irreducible_width t g

end

section

variable {P : Table} {X C : Nodes} {a b c : ℕ}

theorem clean_rep {N : Network X} (d : Dense P X) (fit : Covers N P) (clean : ReflectsAt N P a)
    (g : SN P X C) (i : a ∈ C) : Represents P X C a := by
  exact DominantTaxa.clean_rep d fit clean g i

theorem clean_support {N : Network X} (d : Dense P X) (fit : Covers N P)
    (terminal : ∀ C, Good P X C → C = X ∨ C.card ≤ 1)
    (sn : SN P X C) (proper : C ≠ X) (many : 1 < C.card)
    (i : a ∈ C) : ¬ReflectsAt N P a := by
  exact DominantTaxa.clean_support d fit terminal sn proper many i

theorem follow_three (d : Dense P X) (i : a ∈ X) (j : b ∈ X) (l : c ∈ X)
    (h : Follow P X a b) (g : Follow P X b c) (e : a ≠ c) :
    P b c a ∧ ¬P a b c ∧ ¬P a c b := by
  exact DominantTaxa.follow_three d i j l h g e

theorem branching_sn (d : Dense P X) (i : a ∈ X) (j : b ∈ X) (l : c ∈ X)
    (u : a ≠ b) (v : a ≠ c) (w : b ≠ c)
    (h : (Follow P X a b ∧ Follow P X a c) ∨ (Follow P X b a ∧ Follow P X c a)) :
    SN P X {a,b,c} := by
  exact DominantTaxa.branching_sn d i j l u v w h

end

section

theorem insertion_rows {P : Table} {X C : Nodes} {a b t : ℕ} {f : ℕ → ℕ}
    (d : Dense P (insert t X)) (ind : C ⊆ insert t X)
    (i : a ∈ C) (j : b ∈ C) (q : t ∈ C) (fresh : t ∉ X)
    (ord : Set.InjOn f C) (lt : f a < f t) (later : f t < f b)
    (next : ∀ z ∈ C, f z ≤ f a ∨ f t ≤ f z)
    (adj : Follow P (insert t X) a t)
    (guarded : ∀ u ∈ C, ∀ v ∈ C, f u < f v → AnchorCandidate P (insert t X) u v)
    (external : ∀ z ∈ X, z ∉ C → (P a t z → P a b z) ∧ (P t z a → P b z a)) :
    InsertRows P P X a b t := by
  exact DominantTaxa.insertion_rows d ind i j q fresh ord lt later next adj guarded external

theorem restore_fit {P Q : Table} {X : Nodes} {a b t : ℕ} {M : Template} {s o : ℕ → ℕ}
    (p : Fits P X M s o) (q : InsertRows P Q X a b t)
    (f : t ∉ X) (i : a ∈ X) (j : b ∈ X) (ab : s a = s b) (lt : o a < o b)
    (d : Dense Q (insert t X)) :
    Fits Q (insert t X) M (copySide s a t) (copyPosition o a t) ∧
      (insert t X).image (copySide s a t) = X.image s := by
  exact DominantTaxa.restore_fit p q f i j ab lt d

theorem ordered_collision {P : Table} {X C : Nodes} {z : ℕ} {M : Template}
    {s o f : ℕ → ℕ} (p : Fits P X M s o)
    (inc : C ⊆ X) (last : z ∈ X) (ord : Set.InjOn f C)
    (req : ∀ a ∈ C, ∀ b ∈ C, f a < f b → P b z a)
    (many : (X.image s).card < C.card) :
    ∃ a ∈ C, ∃ b ∈ C, f a < f b ∧ s a = s b ∧ o a < o b := by
  exact DominantTaxa.ordered_collision p inc last ord req many

theorem suppress_member {P : Table} {X : Nodes} {a b : ℕ} {M : Template} {s o : ℕ → ℕ}
    (p : Fits P X M s o) (j : b ∈ X) (n : a ≠ b) (e : s a = s b) :
    Fits P (X.erase a) M s o ∧ (X.erase a).image s = X.image s := by
  exact DominantTaxa.suppress_member p j n e

theorem first_bottom {P : Table} {X : Nodes} {x : ℕ} {M : Template} {s o f : ℕ → ℕ}
    (d : Dense P X) (p : Fits P X M s o) (b : Bottom X s o f)
    (i : x ∈ X) (u : x ≠ f (s x)) :
    AnchorCandidate P X x (f (s x)) ∧
      ∀ y ∈ X, AnchorCandidate P X x y → s x ≤ s y := by
  exact DominantTaxa.first_bottom d p b i u

theorem position_test {P : Table} {X : Nodes} {x y : ℕ} {M : Template} {s o f : ℕ → ℕ}
    (d : Dense P X) (p : Fits P X M s o) (b : Bottom X s o f)
    (i : x ∈ X) (j : y ∈ X) (e : s x = s y) (n : x ≠ y)
    (u : x ≠ f (s x)) (v : y ≠ f (s x)) :
    o x < o y ↔ P y (f (s x)) x := by
  exact DominantTaxa.position_test d p b i j e n u v

end

end DominantTaxaChallenge
