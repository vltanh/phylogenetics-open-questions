module
public import BackboneSplits.Main

@[expose] public section
namespace BackboneSplitsChallenge
open BackboneSplits
variable {α : Type*} [DecidableEq α]
variable {V C : Finset α} {anchor : α} {B : SplitFamily α}
variable {A : α → SplitFamily α}

/-- Theorem 1 (`thm:set`), union over all independently admissible extensions. -/
theorem candidates_eq_union (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (s : Finset α) :
    s ∈ candidates V C B A ↔ ∃ T : SplitFamily α, Admissible V C anchor B A T ∧ s ∈ T := by
  exact BackboneSplitsProof.candidates_eq_union hB hA s

/-- Theorem 1 (`thm:set`), exact feasible class under connected choices. -/
theorem candidates_exact (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x))
    {T : SplitFamily α} (hT : Binary V anchor T) :
    T ⊆ candidates V C B A ↔ Admissible V C anchor B A T := by
  exact BackboneSplitsProof.candidates_exact hB hA hconnected hT

/-- Theorem 1 (`thm:set`), exact enumeration by local powersets. -/
theorem enumeration_exact (hB : Binary C anchor B) (hA : ValidChoices V C B A) :
    enumerate V C B A = candidates V C B A := by
  exact BackboneSplitsProof.enumeration_exact hB hA

/-- Theorem 1 (`thm:set`), exact cardinality including duplicate elimination. -/
theorem output_count (hB : Binary C anchor B) (hA : ValidChoices V C B A) :
    (candidates V C B A).card = (∑ e ∈ B, 2^(OptionalTaxa V C A e).card) +
      (B.biUnion (twigs V C A)).card := by
  exact BackboneSplitsProof.output_count hB hA

/-- Theorem 1 (`thm:set`), bounds for arbitrary placement sets. -/
theorem output_bounds (hB : Binary C anchor B) (hA : ValidChoices V C B A) :
    (∀ e ∈ B, 2^(OptionalTaxa V C A e).card ≤ (candidates V C B A).card) ∧
      (candidates V C B A).card ≤ ∑ e ∈ B, (2^((OptionalTaxa V C A e).card+1)-1) := by
  exact BackboneSplitsProof.output_bounds hB hA

/-- Theorem 1 (`thm:set`), the finer sum bound implies the displayed width bound. -/
theorem width_bound (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x)) {w : ℕ}
    (hw : ∀ e ∈ B, (Hanging V C A e).card ≤ w) :
    (candidates V C B A).card ≤ (2 * C.card - 3) * (2 ^ (w + 1) - 1) := by
  exact BackboneSplitsProof.width_bound hB hA hconnected hw

/-- Proposition 2 (`prop:hull`), simultaneous realization of all hull placements. -/
theorem simultaneous_hull (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (F : α → Finset α) (hF : ∀ x ∈ V \ C, F x ∈ B ∧ Hull (A x) (F x)) :
    ∃ T : SplitFamily α, Binary V anchor T ∧ restrict V C anchor T = B ∧
      T ⊆ candidates V C B A ∧ ∀ x ∈ V \ C, Attaches T C x (F x) := by
  exact BackboneSplitsProof.simultaneous_hull hB hA F hF

/-- Proposition 2 (`prop:hull`), every feasible placement lies inside the hull. -/
theorem feasible_inside_hull (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {T : SplitFamily α} (hT : Binary V anchor T) (hX : T ⊆ candidates V C B A)
    {x : α} (hx : x ∈ V \ C) {f : Finset α} (hf : Attaches T C x f) :
    Hull (A x) f := by
  exact BackboneSplitsProof.feasible_inside_hull hB hA hT hX hx hf

/-- Proposition 2 (`prop:hull`), obstruction to exact representation by any allowed family. -/
theorem disconnected_obstruction (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {x : α} (hx : x ∈ V \ C) (hdisc : ¬ EdgeConnected B (A x)) :
    ¬ ∃ X : SplitFamily α, ∀ T, Binary V anchor T → (T ⊆ X ↔ Admissible V C anchor B A T) := by
  exact BackboneSplitsProof.disconnected_obstruction hB hA hx hdisc

/-- Lemma 3 (`lem:preimage`), inverse images of individual restricted edges are connected. -/
theorem projection_connected (hB : Binary C anchor B) {S : Finset α} (hS : S ⊆ C)
    (hcard : 3 ≤ S.card) {x b : α} (hx : x ∉ C) (hb : b ∈ S) {d : Finset α}
    (hd : d ∈ restrict C S b B) :
    EdgeConnected B (preimage C S anchor b x B d) := by
  exact BackboneSplitsProof.projection_connected hB hS hcard hx hb hd

/-- Lemma 3 (`lem:preimage`), intersections of connected edge sets. -/
theorem placement_intersection {ι : Type*} (I : Finset ι) (F : ι → SplitFamily α)
    (hh : ∀ i ∈ I, EdgeConnected B (F i)) :
    EdgeConnected B (B.filter fun e => ∀ i ∈ I, e ∈ F i) := by
  exact BackboneSplitsProof.placement_intersection I F hh

/-- Proposition 4 (`prop:lower`), side assignments when every outside leaf uses the same edge. -/
theorem fixed_edge_lower (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {e : Finset α} (he : e ∈ B) (hfixed : ∀ x ∈ V \ C, A x = {e}) :
    2 ^ (V \ C).card ≤ (candidates V C B A).card := by
  exact BackboneSplitsProof.fixed_edge_lower hB hA he hfixed

/-- Theorem 5 (`thm:hard`), integer score domination in the quartet padding reduction. -/
theorem dominates (u v a b L : ℕ) (hs : v < u) (_ha : a ≤ L) (hb : b ≤ L) :
    (L + 1) * v + b < (L + 1) * u + a := by
  exact BackboneSplitsProof.dominates u v a b L hs _ha hb

/-- Theorem 5 (`thm:hard`), every quartet is in an original or auxiliary leaf set. -/
theorem padded_coverage {x : α} {D S : Finset α}
    (hx : x ∉ C) (hD : D ⊆ C) (h4 : D.card = 4) (hS : S ⊆ insert x C) (hc : S.card = 4) :
    S ⊆ C ∨ ∃ e ∈ D, S ⊆ (insert x C).erase e := by
  exact BackboneSplitsProof.padded_coverage hx hD h4 hS hc

/-- Theorem 5 (`thm:hard`), optimality transfers to the original profile by restriction. -/
theorem padded_optimal {ι : Type*} {x : α} {D : Finset α}
    (hx : x ∉ C) (ha : anchor ∈ C) (hD : D ⊆ C) (h4 : D.card = 4)
    {I : Finset ι} {Q : ι → Source α} (hQ : ∀ i ∈ I, (Q i).leaves ⊆ C)
    {R : α → Source α} (hR : ∀ e ∈ D, (R e).leaves = (insert x C).erase e)
    {T : SplitFamily α} (hT : Binary (insert x C) anchor T)
    (hbest : ∀ U, Binary (insert x C) anchor U →
      padded C x I Q D R U ≤ padded C x I Q D R T) :
    Binary C anchor (restrict (insert x C) C anchor T) ∧
    ∀ B', Binary C anchor B' →
      score C B' I Q ≤ score C (restrict (insert x C) C anchor T) I Q := by
  exact BackboneSplitsProof.padded_optimal hx ha hD h4 hQ hR hT hbest

/-- Theorem 6 (`thm:screen`), restriction with an arbitrary surviving anchor preserves binarity. -/
theorem restriction_binary {T : SplitFamily α} (hT : Binary V anchor T)
    (hC : C ⊆ V) {b : α} (hb : b ∈ C) (hcard : 3 ≤ C.card) :
    Binary C b (restrict V C b T) := by
  exact BackboneSplitsProof.restriction_binary hT hC hb hcard

/-- Theorem 6 (`thm:screen`), the exact feasible class under hard binary sources. -/
theorem screened_exact (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x))
    {P : Finset (Source α)} (hp : ValidProfile V P)
    {T : SplitFamily α} (hT : Binary V anchor T) :
    T ⊆ screen V P (enumerate V C B A) ↔ Admissible V C anchor B A T ∧ Displays V P T := by
  exact BackboneSplitsProof.screened_exact hB hA hconnected hp hT

/-- Theorem 6 (`thm:screen`), the dynamic program recognizes binary feasibility. -/
theorem dynamic_feasible (V : Finset α) (a : α) (X : SplitFamily α) :
    feasible V a X ↔ ∃ T, Binary V a T ∧ T ⊆ X := by
  exact BackboneSplitsProof.dynamic_feasible V a X

/-- Theorem 6 (`thm:screen`), pruning gives the union of feasible binary trees for any split family. -/
theorem pruning_exact (V : Finset α) (a : α) (X : SplitFamily α) (s : Finset α) :
    s ∈ prune V a X ↔ ∃ T, Binary V a T ∧ T ⊆ X ∧ s ∈ T := by
  exact BackboneSplitsProof.pruning_exact V a X s

/-- Theorem 6 (`thm:screen`), marks from productive root decompositions give exactly the viable splits. -/
theorem marking_exact (V : Finset α) (a : α) (X : SplitFamily α) (s : Finset α) :
    Marked V a X s ↔ s ∈ prune V a X := by
  exact BackboneSplitsProof.marking_exact V a X s

/-- Theorem 6 (`thm:screen`), the minimum pool under all hard source restrictions. -/
theorem screened_union (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x))
    {P : Finset (Source α)} (hp : ValidProfile V P) (s : Finset α) :
    s ∈ prune V anchor (screen V P (enumerate V C B A)) ↔
      ∃ T, Admissible V C anchor B A T ∧ Displays V P T ∧ s ∈ T := by
  exact BackboneSplitsProof.screened_union hB hA hconnected hp s

/-- Corollary 7 (`cor:profile`), the single-taxon tests give connected regions. -/
theorem profile_connected (hB : Binary C anchor B) (P : Finset (Source α)) {x : α}
    (hx : x ∉ C) : EdgeConnected B (profileChoices C B P x) := by
  exact BackboneSplitsProof.profile_connected hB P hx

/-- Corollary 7 (`cor:profile`), exact union for a profile with a distinguished source. -/
theorem profile_union {P : Finset (Source α)} (hp : ValidProfile V P)
    {p : Source α} (hmem : p ∈ P) (s : Finset α) :
    s ∈ profilePool V p P ↔ ∃ T, Binary V p.anchor T ∧ Displays V P T ∧ s ∈ T := by
  exact BackboneSplitsProof.profile_union hp hmem s

/-- Corollary 7 (`cor:profile`), width bound with no consistency assumption. -/
theorem profile_bound {P : Finset (Source α)} (hp : ValidProfile V P)
    {p : Source α} (hmem : p ∈ P) {w : ℕ}
    (hw : ∀ e ∈ p.tree, (Hanging V p.leaves (profileChoices p.leaves p.tree P) e).card ≤ w) :
    (profilePool V p P).card ≤ (2 * p.leaves.card - 3) * (2 ^ (w + 1) - 1) := by
  exact BackboneSplitsProof.profile_bound hp hmem hw

/-- Corollary 7 (`cor:profile`), fallback parameter given by omissions in the chosen source. -/
theorem omissions_bound {P : Finset (Source α)} (hp : ValidProfile V P)
    {p : Source α} (hmem : p ∈ P) :
    (profilePool V p P).card ≤
      (2 * p.leaves.card - 3) * (2 ^ ((V \ p.leaves).card + 1) - 1) := by
  exact BackboneSplitsProof.omissions_bound hp hmem

end BackboneSplitsChallenge
