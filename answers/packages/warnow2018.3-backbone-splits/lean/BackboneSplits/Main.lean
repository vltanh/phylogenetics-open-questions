module
public import BackboneSplits.Dynamic
public import BackboneSplits.Profile

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits
variable {α : Type*} [DecidableEq α]
variable {V C : Finset α} {anchor : α} {B : SplitFamily α}
variable {A : α → SplitFamily α}

/-- Theorem 1 (`thm:set`), union over all independently admissible extensions. -/
theorem candidates_eq_union (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (s : Finset α) :
    s ∈ candidates V C B A ↔ ∃ T : SplitFamily α, Admissible V C anchor B A T ∧ s ∈ T := by
  exact ⟨realize_candidate hB hA,fun ⟨_,ht,hs⟩ => admitted_subset hB hA ht hs⟩

/-- Theorem 1 (`thm:set`), exact feasible class under connected choices. -/
theorem candidates_exact (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x))
    {T : SplitFamily α} (hT : Binary V anchor T) :
    T ⊆ candidates V C B A ↔ Admissible V C anchor B A T := by
  refine ⟨fun hX => ⟨hT,(trace_binary hT).trans (restricted_equal hB hA hT hX),?_⟩,
    admitted_subset hB hA⟩
  intro x hx
  obtain ⟨f,hf⟩ := attach_exists hT hA.1 hB.1 hB.2.1 hx
  obtain ⟨he,hh⟩ := placement_in_hull hB hA hT hX hx hf
  exact ⟨_,hconnected x hx _ he hh,hf⟩

/-- Theorem 1 (`thm:set`), exact enumeration by local powersets. -/
theorem enumeration_exact (hB : Binary C anchor B) (hA : ValidChoices V C B A) :
    enumerate V C B A = candidates V C B A := by
  exact computed_candidates hB hA

/-- Theorem 1 (`thm:set`), exact cardinality including duplicate elimination. -/
theorem output_count (hB : Binary C anchor B) (hA : ValidChoices V C B A) :
    (candidates V C B A).card = (∑ e ∈ B, 2^(OptionalTaxa V C A e).card) +
      (B.biUnion (twigs V C A)).card := by
  exact candidate_count hB hA

/-- Theorem 1 (`thm:set`), bounds for arbitrary placement sets. -/
theorem output_bounds (hB : Binary C anchor B) (hA : ValidChoices V C B A) :
    (∀ e ∈ B, 2^(OptionalTaxa V C A e).card ≤ (candidates V C B A).card) ∧
      (candidates V C B A).card ≤ ∑ e ∈ B, (2^((OptionalTaxa V C A e).card+1)-1) := by
  exact ⟨fun _ he => local_bound hB hA he,fine_bound hB hA⟩

/-- Theorem 1 (`thm:set`), the finer sum bound implies the displayed width bound. -/
theorem width_bound (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x)) {w : ℕ}
    (hw : ∀ e ∈ B, (Hanging V C A e).card ≤ w) :
    (candidates V C B A).card ≤ (2 * C.card - 3) * (2 ^ (w + 1) - 1) := by
  apply (output_bounds hB hA).2.trans
  calc
    _ ≤ ∑ _e ∈ B,(2^(w+1)-1) := by
      apply Finset.sum_le_sum
      intro e he
      rw [optional_hanging he hconnected]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (hw e he))) _
    _ = _ := by simp [binary_size hB]

/-- Proposition 2 (`prop:hull`), simultaneous realization of all hull placements. -/
theorem simultaneous_hull (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (F : α → Finset α) (hF : ∀ x ∈ V \ C, F x ∈ B ∧ Hull (A x) (F x)) :
    ∃ T : SplitFamily α, Binary V anchor T ∧ restrict V C anchor T = B ∧
      T ⊆ candidates V C B A ∧ ∀ x ∈ V \ C, Attaches T C x (F x) := by
  obtain ⟨T,hT,hh⟩ := realize hB hA.1 (fun y hy => (hF y hy).1)
  exact ⟨T,hT.1,(trace_binary hT.1).trans hT.2.1,extends_subset hB hA hT hF (.inl hh),hT.2.2⟩

/-- Proposition 2 (`prop:hull`), every feasible placement lies inside the hull. -/
theorem feasible_inside_hull (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {T : SplitFamily α} (hT : Binary V anchor T) (hX : T ⊆ candidates V C B A)
    {x : α} (hx : x ∈ V \ C) {f : Finset α} (hf : Attaches T C x f) :
    Hull (A x) f := by
  exact (placement_in_hull hB hA hT hX hx hf).2

/-- Proposition 2 (`prop:hull`), obstruction to exact representation by any allowed family. -/
theorem disconnected_obstruction (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {x : α} (hx : x ∈ V \ C) (hdisc : ¬ EdgeConnected B (A x)) :
    ¬ ∃ X : SplitFamily α, ∀ T, Binary V anchor T → (T ⊆ X ↔ Admissible V C anchor B A T) := by
  rintro ⟨X,hX⟩
  have hsub : candidates V C B A ⊆ X := by
    intro s hs
    obtain ⟨T,ht,hs'⟩ := (candidates_eq_union hB hA _).mp hs
    exact (hX T ht.1).mpr ht hs'
  obtain ⟨F,hF,hbad⟩ := pick_bad hA hdisc
  obtain ⟨T,hT,_,ht,hf⟩ := simultaneous_hull hB hA F hF
  obtain ⟨g,hg,ha⟩ := ((hX T hT).mp (ht.trans hsub)).2.2 x hx
  exact hbad (attach_unique (binary_nested hT) ha (hf _ hx) ▸ hg)

/-- Lemma 3 (`lem:preimage`), inverse images of individual restricted edges are connected. -/
theorem projection_connected (hB : Binary C anchor B) {S : Finset α} (hS : S ⊆ C)
    (hcard : 3 ≤ S.card) {x b : α} (hx : x ∉ C) (hb : b ∈ S) {d : Finset α}
    (hd : d ∈ restrict C S b B) :
    EdgeConnected B (preimage C S anchor b x B d) := by
  exact preimage_connected hB hS hx hb (binary_nonempty (rotated_binary hB hS hb hcard) hd)
    (Finset.mem_erase.mp hd).2

/-- Lemma 3 (`lem:preimage`), intersections of connected edge sets. -/
theorem placement_intersection {ι : Type*} (I : Finset ι) (F : ι → SplitFamily α)
    (hh : ∀ i ∈ I, EdgeConnected B (F i)) :
    EdgeConnected B (B.filter fun e => ∀ i ∈ I, e ∈ F i) := by
  exact intersects I F hh

/-- Proposition 4 (`prop:lower`), side assignments when every outside leaf uses the same edge. -/
theorem fixed_edge_lower (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    {e : Finset α} (he : e ∈ B) (hfixed : ∀ x ∈ V \ C, A x = {e}) :
    2 ^ (V \ C).card ≤ (candidates V C B A).card := by
  apply le_trans _ ((output_bounds hB hA).1 _ he)
  refine Nat.pow_le_pow_right (by decide) (Finset.card_le_card fun x hx => ?_)
  exact optional_hull.mpr ⟨hx,.inl (by simp [hfixed x hx])⟩

/-- Theorem 5 (`thm:hard`), integer score domination in the quartet padding reduction. -/
theorem dominates (u v a b L : ℕ) (hs : v < u) (_ha : a ≤ L) (hb : b ≤ L) :
    (L + 1) * v + b < (L + 1) * u + a := by
  have hv : v + 1 ≤ u := hs
  calc
    (L + 1) * v + b ≤ (L + 1) * v + L := Nat.add_le_add_left hb _
    _ < (L + 1) * (v + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ (L + 1) * u + a := by
      exact (Nat.mul_le_mul_left (L + 1) hv).trans (Nat.le_add_right _ _)

/-- Theorem 5 (`thm:hard`), every quartet is in an original or auxiliary leaf set. -/
theorem padded_coverage {x : α} {D S : Finset α}
    (hx : x ∉ C) (hD : D ⊆ C) (h4 : D.card = 4) (hS : S ⊆ insert x C) (hc : S.card = 4) :
    S ⊆ C ∨ ∃ e ∈ D, S ⊆ (insert x C).erase e := by
  exact cover_quartets hx hD h4 hS hc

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
  have hcard := Finset.card_le_card hD
  refine ⟨rotated_binary hT (Finset.subset_insert _ _) ha (by omega), ?_⟩
  intro B' hB'
  by_contra! hscore
  obtain ⟨U,hu,hs⟩ := padded_comparison hx hD h4 hR hQ hB' hscore
    (fun u v p q => dominates u v p q _)
  exact hs.not_ge (hbest U hu)

/-- Theorem 6 (`thm:screen`), restriction with an arbitrary surviving anchor preserves binarity. -/
theorem restriction_binary {T : SplitFamily α} (hT : Binary V anchor T)
    (hC : C ⊆ V) {b : α} (hb : b ∈ C) (hcard : 3 ≤ C.card) :
    Binary C b (restrict V C b T) := by
  exact rotated_binary hT hC hb hcard

/-- Theorem 6 (`thm:screen`), the exact feasible class under hard binary sources. -/
theorem screened_exact (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x))
    {P : Finset (Source α)} (hp : ValidProfile V P)
    {T : SplitFamily α} (hT : Binary V anchor T) :
    T ⊆ screen V P (enumerate V C B A) ↔ Admissible V C anchor B A T ∧ Displays V P T := by
  rw [screen_iff hT hp,enumeration_exact hB hA,candidates_exact hB hA hconnected hT]

/-- Theorem 6 (`thm:screen`), the dynamic program recognizes binary feasibility. -/
theorem dynamic_feasible (V : Finset α) (a : α) (X : SplitFamily α) :
    feasible V a X ↔ ∃ T, Binary V a T ∧ T ⊆ X := by
  exact feasible_iff

/-- Theorem 6 (`thm:screen`), pruning gives the union of feasible binary trees for any split family. -/
theorem pruning_exact (V : Finset α) (a : α) (X : SplitFamily α) (s : Finset α) :
    s ∈ prune V a X ↔ ∃ T, Binary V a T ∧ T ⊆ X ∧ s ∈ T := by
  exact prune_iff s

/-- Theorem 6 (`thm:screen`), marks from productive root decompositions give exactly the viable splits. -/
theorem marking_exact (V : Finset α) (a : α) (X : SplitFamily α) (s : Finset α) :
    Marked V a X s ↔ s ∈ prune V a X := by
  exact mark_iff s

/-- Theorem 6 (`thm:screen`), the minimum pool under all hard source restrictions. -/
theorem screened_union (hB : Binary C anchor B) (hA : ValidChoices V C B A)
    (hconnected : ∀ x ∈ V \ C, EdgeConnected B (A x))
    {P : Finset (Source α)} (hp : ValidProfile V P) (s : Finset α) :
    s ∈ prune V anchor (screen V P (enumerate V C B A)) ↔
      ∃ T, Admissible V C anchor B A T ∧ Displays V P T ∧ s ∈ T := by
  rw [pruning_exact]
  constructor
  · rintro ⟨T,hT,hsub,hs⟩
    obtain ⟨had,hd⟩ := (screened_exact hB hA hconnected hp hT).mp hsub
    exact ⟨_,had,hd,hs⟩
  rintro ⟨T,had,hd,hs⟩
  exact ⟨_,had.1,(screened_exact hB hA hconnected hp had.1).mpr ⟨had,hd⟩,hs⟩

/-- Corollary 7 (`cor:profile`), the single-taxon tests give connected regions. -/
theorem profile_connected (hB : Binary C anchor B) (P : Finset (Source α)) {x : α}
    (hx : x ∉ C) : EdgeConnected B (profileChoices C B P x) := by
  exact choices_connected hB hx P
    (fun _ hS hcard _ hb _ hd => projection_connected hB hS hcard hx hb hd)

/-- Corollary 7 (`cor:profile`), exact union for a profile with a distinguished source. -/
theorem profile_union {P : Finset (Source α)} (hp : ValidProfile V P)
    {p : Source α} (hmem : p ∈ P) (s : Finset α) :
    s ∈ profilePool V p P ↔ ∃ T, Binary V p.anchor T ∧ Displays V P T ∧ s ∈ T := by
  obtain ⟨hc,hB⟩ := hp _ hmem
  unfold profilePool
  dsimp only
  split
  · rename_i hn
    have ha : ValidChoices V p.leaves p.tree (profileChoices p.leaves p.tree P) :=
      ⟨hc,fun _ hx => ⟨hn _ hx,Finset.filter_subset _ _⟩⟩
    have hcon := fun x (hx : x ∈ V \ p.leaves) =>
      profile_connected hB P (Finset.mem_sdiff.mp hx).2
    rw [screened_union hB ha hcon hp]
    exact ⟨fun ⟨_,had,hd,hs⟩ => ⟨_,had.1,hd,hs⟩,
      fun ⟨_,ht,hd,hs⟩ => ⟨_,displayed_choices hp hmem ht hd,hd,hs⟩⟩
  rename_i hn
  refine ⟨fun h => False.elim (Finset.notMem_empty s h),?_⟩
  rintro ⟨T,hT,hd,_⟩
  apply False.elim
  apply hn
  intro x hx
  obtain ⟨f,hf,_⟩ := (displayed_choices hp hmem hT hd).2.2 x hx
  exact ⟨f,hf⟩

/-- Corollary 7 (`cor:profile`), width bound with no consistency assumption. -/
theorem profile_bound {P : Finset (Source α)} (hp : ValidProfile V P)
    {p : Source α} (hmem : p ∈ P) {w : ℕ}
    (hw : ∀ e ∈ p.tree, (Hanging V p.leaves (profileChoices p.leaves p.tree P) e).card ≤ w) :
    (profilePool V p P).card ≤ (2 * p.leaves.card - 3) * (2 ^ (w + 1) - 1) := by
  obtain ⟨hc,hB⟩ := hp _ hmem
  unfold profilePool
  dsimp only
  split
  · rename_i hn
    have ha : ValidChoices V p.leaves p.tree (profileChoices p.leaves p.tree P) :=
      ⟨hc,fun _ hx => ⟨hn _ hx,Finset.filter_subset _ _⟩⟩
    have hcon := fun x (hx : x ∈ V \ p.leaves) =>
      profile_connected hB P (Finset.mem_sdiff.mp hx).2
    rw [enumeration_exact hB ha]
    apply le_trans _ (width_bound hB ha hcon hw)
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  simp

/-- Corollary 7 (`cor:profile`), fallback parameter given by omissions in the chosen source. -/
theorem omissions_bound {P : Finset (Source α)} (hp : ValidProfile V P)
    {p : Source α} (hmem : p ∈ P) :
    (profilePool V p P).card ≤
      (2 * p.leaves.card - 3) * (2 ^ ((V \ p.leaves).card + 1) - 1) := by
  exact profile_bound hp hmem (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _))

end BackboneSplitsProof
