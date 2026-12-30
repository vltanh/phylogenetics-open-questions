module

public import BiconvexInput.CoverDefs
public import BiconvexInput.ProbeDefs
public import BiconvexInput.ScanDefs
public import BiconvexInput.SiteDefs

@[expose] public section
namespace BiconvexInputChallenge
open BiconvexInput Finset

theorem columns_iff {m n : ℕ} (l r t : Fin m → ℕ) (bound : ∀ i, r i < n) :
    RowConvex (fun j i => intervals n l r i j) t ↔ columnOrder l r t := by
  sorry

theorem shape_columns {m : ℕ} (l r t : Fin m → ℕ) (h : smooth l r t) :
    columnOrder l r t := by
  sorry

theorem prefix_side {m : ℕ} (l r t : Fin m → ℕ) (lr : ∀ i, l i ≤ r i)
    (br : bridges l r) (h : columnOrder l r t) (x y : Fin m) (k : ℕ)
    (lo : l x ≤ k) (hi : k < l y) (z : Fin m) (hz : l z ≤ k ∧ k ≤ r z) :
    t x < t y ↔ t z < t y := by
  sorry

theorem prefix_convex {m : ℕ} (l r t : Fin m → ℕ) (lr : ∀ i, l i ≤ r i)
    (br : bridges l r) (h : columnOrder l r t) (inj : Function.Injective t)
    (x y z : Fin m) (a : t x ≤ t y) (b : t y ≤ t z) :
    l y ≤ max (l x) (l z) := by
  sorry

theorem columns_shape {m n : ℕ} (l r t : Fin m → ℕ) (valid : ∀ i, l i ≤ r i ∧ r i < n)
    (br : bridges l r) (h : columnOrder l r t) (inj : Function.Injective t) :
    smooth l r t := by
  sorry

theorem choose_anchors {m : ℕ} (l r : Fin m → ℕ) (p : 0 < m) :
    ∃ a b, anchors l r a b := by
  sorry

theorem outer_end {m : ℕ} (l r t : Fin m → ℕ) (a b : Fin m)
    (extrema : anchors l r a b) (shape : smooth l r t)
    (x : Fin m) (hx : outer l r a b x) : t x ≤ t a ∨ t b ≤ t x := by
  sorry

theorem shape_obstruction {m : ℕ} (l r t : Fin m → ℕ) (a b : Fin m)
    (ex : anchors l r a b) (sh : smooth l r t) : noTriple l r a b := by
  sorry

theorem endpoint_injective {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (a b : Fin m) :
    Function.Injective (endpointRank n l r a b) := by
  sorry

theorem endpoint_blocks {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ex : anchors l r a b) (ok : noTriple l r a b)
    (x y : Fin m) (e : endpointRank n l r a b x ≤ endpointRank n l r a b y) :
    ((outer l r a b y ∧ ¬ earlier l r a b y) → l y ≤ l x) ∧
    (¬ (outer l r a b x ∧ ¬ earlier l r a b x) → l x ≤ l y) ∧
    ((outer l r a b x ∧ earlier l r a b x) → r y ≤ r x) ∧
    (¬ (outer l r a b y ∧ earlier l r a b y) → r x ≤ r y) := by
  sorry

theorem endpoint_shape {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ex : anchors l r a b) (ok : noTriple l r a b) :
    smooth l r (endpointRank n l r a b) := by
  sorry

theorem endpoint_order {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ex : anchors l r a b) (ok : noTriple l r a b) :
    Function.Injective (endpointRank n l r a b) ∧
      RowConvex (intervals n l r) Fin.val ∧
      RowConvex (fun j i => intervals n l r i j) (endpointRank n l r a b) := by
  sorry

theorem endpoint_criterion {m n : ℕ} (l r : Fin m → ℕ) (a b : Fin m)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (br : bridges l r) (ex : anchors l r a b) :
    Biconvex (intervals n l r) ↔ noTriple l r a b := by
  sorry

theorem first_available {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (s : Finset (Fin m))
    (f : Fin m → ℕ) (x : Fin m) :
    ∃ k, (available l r s f x k ∨ k = n) ∧
      ∀ j, available l r s f x j → k ≤ j := by
  sorry

theorem greedy_step {m n : ℕ} (l r : Fin m → ℕ) (s : Finset (Fin m))
    (f : Fin m → ℕ) (x : Fin m) (k : ℕ) (hx : x ∉ s)
    (last : ∀ y ∈ s, r y ≤ r x) (old : schedule n l r s f)
    (choice : available l r s f x k ∨ k = n)
    (least : ∀ j, available l r s f x j → k ≤ j) :
    schedule n l r (insert x s) (Function.update f x k) := by
  sorry

theorem greedy_schedule {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (s : Finset (Fin m)) :
    ∃ f, schedule n l r s f := by
  sorry

theorem mark_rule {m : ℕ} (n : ℕ) (l r f : Fin m → ℕ) (j : ℕ) :
    marked n l r f j ↔
      (∃ x, f x = n ∧ l x ≤ j ∧ j ≤ r x) ∨
      (∃ x, j < f x ∧ marked n l r f (f x) ∧ l x ≤ j) := by
  sorry

theorem marked_owner {m n : ℕ} (l r f : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ok : schedule n l r univ f)
    (j : ℕ) (hj : marked n l r f j) :
    j < n ∧ ∃ y, f y = j ∧ ∀ k, j ≤ k → k ≤ r y → marked n l r f k := by
  sorry

theorem sweep_covers {m n : ℕ} (l r f : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ok : schedule n l r univ f) :
    Covers (intervals n l r) (rowCover n l r f) (colCover n l r f) := by
  sorry

theorem sweep_size {m n : ℕ} (l r f : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) (ok : schedule n l r univ f) :
    (rowCover n l r f).card + (colCover n l r f).card = (matched n f).card := by
  sorry

theorem schedule_bound {m n : ℕ} (l r f : Fin m → ℕ)
    (ok : schedule n l r univ f) (A : Finset (Fin m)) (B : Finset (Fin n))
    (cover : Covers (intervals n l r) A B) :
    (matched n f).card ≤ A.card+B.card := by
  sorry

theorem compact_cover {m n : ℕ} (l r : Fin m → ℕ)
    (valid : ∀ i, l i ≤ r i ∧ r i < n) :
    ∃ f, schedule n l r univ f ∧
      Covers (intervals n l r) (rowCover n l r f) (colCover n l r f) ∧
      CoverNumber (intervals n l r) ((rowCover n l r f).card + (colCover n l r f).card) := by
  sorry

theorem connected_of_hub {L R : Type*} {E : BiGraph L R}
    (hub : L ⊕ R) (h : ∀ v, Walk E hub v) : Connected E := by
  sorry

theorem connected_mono {L R : Type*} {E F : BiGraph L R}
    (h : ∀ x y, E x y → F x y) (hc : Connected E) : Connected F := by
  sorry

theorem matching_lower_bound {L R : Type*} [DecidableEq L] [DecidableEq R]
    {E : BiGraph L R} {k : ℕ} (l : Fin k → L) (r : Fin k → R)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (he : ∀ i, E (l i) (r i)) (A : Finset L) (B : Finset R)
    (hc : Covers E A B) : k ≤ A.card + B.card := by
  sorry

theorem cover_unique {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : BiGraph L R) (a b : ℕ) (x : CoverNumber E a) (y : CoverNumber E b) :
    a = b := by
  sorry

theorem coverBase_connected (p q : ℕ) : Connected (coverBase p q) := by
  sorry

theorem coverPlus_connected {p q : ℕ} (a : Fin p) (b : Fin q) :
    Connected (coverPlus a b) := by
  sorry

theorem coverBase_chain (p q : ℕ) : Chain (coverBase p q) := by
  sorry

theorem coverPlus_chain {p q : ℕ} (a : Fin p) (b : Fin q) :
    Chain (coverPlus a b) := by
  sorry

theorem coverBase_biconvex (p q : ℕ) : Biconvex (coverBase p q) := by
  sorry

theorem specialRank_injective {p : ℕ} (a : Fin p) :
    Function.Injective (specialRank a) := by
  sorry

theorem coverPlus_biconvex {p q : ℕ} (a : Fin p) (b : Fin q) :
    Biconvex (coverPlus a b) := by
  sorry

theorem coverBase_number {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    CoverNumber (coverBase p q) 2 := by
  sorry

theorem coverPlus_number {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a : Fin p) (b : Fin q) : CoverNumber (coverPlus a b) 3 := by
  sorry

theorem cover_family {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    Connected (coverBase p q) ∧ Chain (coverBase p q) ∧
      Biconvex (coverBase p q) ∧ CoverNumber (coverBase p q) 2 ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (coverPlus a b) ∧ Chain (coverPlus a b) ∧
          Biconvex (coverPlus a b) ∧ CoverNumber (coverPlus a b) 3) := by
  sorry

theorem recognitionBase_biconvex (p q : ℕ) :
    Biconvex (recognitionBase p q) := by
  sorry

theorem recognitionBase_connected (p q : ℕ) :
    Connected (recognitionBase p q) := by
  sorry

theorem recognitionPlus_connected {p q : ℕ} (a : Fin p) (b : Fin q) :
    Connected (recognitionPlus a b) := by
  sorry

theorem six_cycle_obstruction {L R : Type*} {E : BiGraph L R}
    (x₀ x₁ x₂ : L) (y₀ y₁ y₂ : R)
    (h00 : E x₀ y₀) (h02 : E x₀ y₂) (h01 : ¬ E x₀ y₁)
    (h10 : E x₁ y₀) (h11 : E x₁ y₁) (h12 : ¬ E x₁ y₂)
    (h21 : E x₂ y₁) (h22 : E x₂ y₂) (h20 : ¬ E x₂ y₀) : ¬ Biconvex E := by
  sorry

theorem recognitionPlus_not_biconvex {p q : ℕ} (a : Fin p) (b : Fin q) :
    ¬ Biconvex (recognitionPlus a b) := by
  sorry

theorem recognition_family (p q : ℕ) :
    Connected (recognitionBase p q) ∧ Biconvex (recognitionBase p q) ∧
      (∀ a : Fin p, ∀ b : Fin q,
        Connected (recognitionPlus a b) ∧ ¬ Biconvex (recognitionPlus a b)) := by
  sorry

theorem approximation_gap {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (a : Fin p) (b : Fin q) (ρ : ℝ) (hρ : ρ < 3/2)
    (A₀ A₁ : Finset (Fin (p+1))) (B₀ B₁ : Finset (Fin (q+1)))
    (h₀ : ((A₀.card+B₀.card : ℕ) : ℝ) ≤ ρ*2)
    (h₁ : Covers (coverPlus a b) A₁ B₁) :
    A₀.card+B₀.card < 3 ∧ 3 ≤ A₁.card+B₁.card := by
  sorry

theorem transcript_stability {Cell Out : Type*} (D : QueryTree Cell Out)
    (f g : Cell → Bool) :
    (∀ c ∈ D.transcript f, f c = g c) →
      D.eval f = D.eval g ∧ D.transcript f = D.transcript g := by
  sorry

theorem eval_eq_of_unqueried {Cell I Out : Type*} (D : QueryTree Cell Out)
    (base : Cell → Bool) (changed : I → Cell → Bool) (cell : I → Cell)
    (hchange : OneChange base changed cell) (i : I)
    (hmiss : cell i ∉ D.transcript base) : D.eval base = D.eval (changed i) := by
  sorry

theorem deterministic_query_bound {Cell I Out : Type*} [Fintype I] [DecidableEq Cell]
    (D : QueryTree Cell Out) (base : Cell → Bool) (changed : I → Cell → Bool)
    (cell : I → Cell) (hinj : Function.Injective cell)
    (hchange : OneChange base changed cell)
    (hdiff : ∀ i, D.eval base ≠ D.eval (changed i)) :
    Fintype.card I ≤ (D.transcript base).length := by
  sorry

theorem randomized_query_bound {Seed Cell I Out : Type*}
    [Fintype Seed] [Fintype I] [DecidableEq Cell]
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree Cell Out)
    (base : Cell → Bool) (changed : I → Cell → Bool) (cell : I → Cell)
    (hinj : Function.Injective cell) (hchange : OneChange base changed cell)
    (answer₀ : Out) (answer : I → Out) (hdiff : ∀ i, answer₀ ≠ answer i)
    (ε : ℝ) (h₀ : error weight algorithm base answer₀ ≤ ε)
    (h₁ : ∀ i, error weight algorithm (changed i) (answer i) ≤ ε) :
    (1-2*ε) * (Fintype.card I : ℝ) ≤ expectedQueries weight algorithm base := by
  sorry

theorem coverCell_injective {p q : ℕ} :
    Function.Injective (@coverCell p q) := by
  sorry

theorem recognitionCell_injective {p q : ℕ} :
    Function.Injective (@recognitionCell p q) := by
  sorry

theorem cover_oneChange (p q : ℕ) :
    OneChange (coverOracle p q) (@coverChanged p q) coverCell := by
  sorry

theorem recognition_oneChange (p q : ℕ) :
    OneChange (recognitionOracle p q) (@recognitionChanged p q) recognitionCell := by
  sorry

theorem cover_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (h₀ : D.eval (coverOracle p q) = 2)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (coverChanged i) = 3) :
    p*q ≤ (D.transcript (coverOracle p q)).length := by
  sorry

theorem recognition_deterministic_bound {p q : ℕ}
    (D : QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (h₀ : D.eval (recognitionOracle p q) = true)
    (h₁ : ∀ i : Fin p × Fin q, D.eval (recognitionChanged i) = false) :
    p*q ≤ (D.transcript (recognitionOracle p q)).length := by
  sorry

theorem cover_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+1) × Fin (q+1)) ℕ)
    (ε : ℝ) (h₀ : error weight algorithm (coverOracle p q) 2 ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (coverChanged i) 3 ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (coverOracle p q) := by
  sorry

theorem recognition_randomized_bound {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin (p+2) × Fin (q+2)) Bool)
    (ε : ℝ) (h₀ : error weight algorithm (recognitionOracle p q) true ≤ ε)
    (h₁ : ∀ i : Fin p × Fin q, error weight algorithm (recognitionChanged i) false ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (recognitionOracle p q) := by
  sorry

theorem separate_sites {L R : Type*} (E : BiGraph L R) (d : Option (L × R)) :
    (∀ x, ∃ a, sites E d a x) ∧ Function.Injective (fun x => fun a => sites E d a x) := by
  sorry

theorem cross_conflict {L R : Type*} (E : BiGraph L R) (d : Option (L × R))
    (active : ∀ x, ∃ y, E x y) (fresh : ∀ x y, d = some (x,y) → ¬ E x y) (x : L) (y : R) :
    conflict (sites E d) (.inl x) (.inr y) ↔ includePair E d x y := by
  sorry

theorem conflict_graph {L R : Type*} (E : BiGraph L R) (d : Option (L × R))
    (active : ∀ x, ∃ y, E x y) (fresh : ∀ x y, d = some (x,y) → ¬ E x y)
    (x y : L ⊕ R) : conflict (sites E d) x y ↔ Adj (includePair E d) x y := by
  sorry

theorem site_injective {L R : Type*} (E : BiGraph L R) : Function.Injective (siteCell E) := by
  sorry

theorem site_change {L R I : Type*} (E : BiGraph L R) (c : I → L × R) :
    OneChange (siteOracle E none) (fun i => siteOracle E (some (c i))) (siteCell E ∘ c) := by
  sorry

theorem sequence_deterministic {L R I Out : Type*} [Fintype I] [DecidableEq L] [DecidableEq R]
    (E : BiGraph L R) (c : I → L × R) (hc : Function.Injective c)
    (D : QueryTree (Records E × (L ⊕ R)) Out)
    (diff : ∀ i, D.eval (siteOracle E none) ≠ D.eval (siteOracle E (some (c i)))) :
    Fintype.card I ≤ (D.transcript (siteOracle E none)).length := by
  sorry

theorem sequence_randomized {L R I S Out : Type*} [Fintype I] [Fintype S]
    [DecidableEq L] [DecidableEq R] (E : BiGraph L R) (c : I → L × R)
    (hc : Function.Injective c) (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (D : S → QueryTree (Records E × (L ⊕ R)) Out)
    (a b : Out) (ne : a ≠ b) (ε : ℝ)
    (h : error weight D (siteOracle E none) a ≤ ε)
    (g : ∀ i, error weight D (siteOracle E (some (c i))) b ≤ ε) :
    (1-2*ε) * (Fintype.card I : ℝ) ≤ expectedQueries weight D (siteOracle E none) := by
  sorry

theorem cover_sites {p q : ℕ} (i : Fin p × Fin q) :
    Function.Injective (@coverCell p q) ∧
    (∀ x y, conflict (sites (coverBase p q) none) x y ↔ Adj (coverBase p q) x y) ∧
    (∀ x y, conflict (sites (coverBase p q) (some (coverCell i))) x y ↔
      Adj (coverPlus i.1 i.2) x y) := by
  sorry

theorem recognition_sites {p q : ℕ} (i : Fin p × Fin q) :
    Function.Injective (@recognitionCell p q) ∧
    (∀ x y, conflict (sites (recognitionBase p q) none) x y ↔
      Adj (recognitionBase p q) x y) ∧
    (∀ x y, conflict (sites (recognitionBase p q) (some (recognitionCell i))) x y ↔
      Adj (recognitionPlus i.1 i.2) x y) := by
  sorry

theorem labels_injective {n : ℕ} :
    Function.Injective (@twinLabel n) ∧ Function.Injective (@rowLabel n) := by
  sorry

theorem row_neighbors {p q : ℕ} (F : Fin p × Fin q → Bool) (x : Twin p) :
    (∀ y, twinGraph F (some x) y ↔ ∃ j, switchRow F x j = y) ∧
      StrictMono (fun j => twinLabel (switchRow F x j)) := by
  sorry

theorem col_neighbors {p q : ℕ} (F : Fin p × Fin q → Bool) (y : Twin q) :
    switchCol F y none = none ∧ (∀ x, twinGraph F x y ↔ ∃ i, switchCol F y i = x) ∧
      StrictMono (fun i => rowLabel (switchCol F y (some i))) ∧
      ∀ i, 0 < rowLabel (switchCol F y (some i)) := by
  sorry

theorem list_degrees {p q : ℕ} (F : Fin p × Fin q → Bool) :
    (∀ x : Twin p, Nat.card {y // twinGraph F (some x) y} = q) ∧
    (∀ y : Twin q, Nat.card {x // twinGraph F x y} = p+1) ∧
    Nat.card {y // twinGraph F none y} = 2*q := by
  sorry

theorem twin_connected {p q : ℕ} (F : Fin p × Fin q → Bool) (hq : 0 < q) :
    Connected (twinGraph F) := by
  sorry

theorem cycle_obstruction {L R : Type*} (E : BiGraph L R) (u v w t : L)
    (a b c d : R)
    (x : E u a ∧ E u b ∧ ¬ E u c ∧ ¬ E u d)
    (y : E v b ∧ E v c ∧ ¬ E v d ∧ ¬ E v a)
    (z : E w c ∧ E w d ∧ ¬ E w a ∧ ¬ E w b)
    (s : E t d ∧ E t a ∧ ¬ E t b ∧ ¬ E t c) :
    ¬ Biconvex E := by
  sorry

theorem toggle_not_biconvex {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (k : Fin p × Fin q) : ¬ Biconvex (twinGraph (toggle k)) := by
  sorry

theorem blank_biconvex (p q : ℕ) : Biconvex (twinGraph (blank p q)) := by
  sorry

theorem switched_answers {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    recognized (blank p q) = true ∧
    ∀ i : Fin p × Fin q, recognized (toggle i) = false := by
  sorry

theorem toggle_change (p q : ℕ) :
    OneChange (blank p q) (@toggle p q) id := by
  sorry

theorem list_deterministic {p q : ℕ} (D : QueryTree (Fin p × Fin q) Bool)
    (yes : D.eval (blank p q) = true) (no : ∀ i, D.eval (toggle i) = false) :
    p*q ≤ (D.transcript (blank p q)).length := by
  sorry

theorem list_randomized {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin p × Fin q) Bool) (ε : ℝ)
    (yes : error weight algorithm (blank p q) true ≤ ε)
    (no : ∀ i, error weight algorithm (toggle i) false ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (blank p q) := by
  sorry

theorem read_entry {p q : ℕ} (F : Fin p × Fin q → Bool) (x : Twin p) (y : Twin q) :
    readProbe F (.edge x y) = 1 ↔ twinGraph F (some x) y := by
  sorry

theorem probe_cell {p q : ℕ} (F : Fin p × Fin q → Bool) (c : Probe p q) :
    readProbe F c = readProbe (fun _ => F (address c)) c := by
  sorry

theorem probe_simulation {p q : ℕ} {Out : Type*} (F : Fin p × Fin q → Bool)
    (D : ListTree p q Out) :
    (compileList D).eval F = listEval F D ∧
      ((compileList D).transcript F).length = probes F D := by
  sorry

theorem sorted_list_bound {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (D : ListTree p q Bool)
    (yes : listEval (blank p q) D = recognized (blank p q))
    (no : ∀ i, listEval (toggle i) D = recognized (toggle i)) :
    p*q ≤ probes (blank p q) D := by
  sorry

theorem sorted_list_randomized {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {S : Type*} [Fintype S] (weight : S → ℝ) (hw : ∀ s, 0 ≤ weight s)
    (hsum : ∑ s, weight s = 1) (D : S → ListTree p q Bool) (ε : ℝ)
    (yes : listError weight D (blank p q) ≤ ε)
    (no : ∀ i, listError weight D (toggle i) ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectation weight (fun s => (probes (blank p q) (D s) : ℝ)) := by
  sorry

theorem consistent_graph {m n : ℕ} (l r : Fin m → ℕ) (bound : ∀ x, r x < n)
    (ok : consistent l r) : Biconvex (intervals n l r) := by
  sorry

theorem stair_order (k : ℕ) : Monotone (stairL k) ∧ Monotone (stairR k) := by
  sorry

theorem stair_biconvex (k : ℕ) : Biconvex (stair k) := by
  sorry

theorem stair_diagonal (k : ℕ) (x : Fin (24*k)) : stair k x x := by
  sorry

theorem switch_rows {k : ℕ} (i : Fin k) :
    let a := 8*k+4*i.val
    let c := 16*k+4*i.val
    stairL k a = 4*i.val ∧ stairL k (a+2) = 4*i.val+1 ∧
    stairL k c = a+1 ∧ stairL k (c+1) = a+3 ∧
    shiftL k i.val a = 4*i.val+1 ∧ shiftR k i.val a = a+1 ∧
    shiftL k i.val (a+2) = 4*i.val ∧ shiftR k i.val (a+2) = a+1 ∧
    shiftL k i.val c = a+2 ∧ shiftR k i.val c = c+1 ∧
    shiftL k i.val (c+1) = a+2 ∧ shiftR k i.val (c+1) = c := by
  sorry

theorem shifted_biconvex {k : ℕ} (i : Fin k) : Biconvex (shifted i) := by
  sorry

theorem stair_cover (k : ℕ) : CoverNumber (stair k) (24*k) := by
  sorry

theorem shifted_upper {k : ℕ} (i : Fin k) :
    ∃ A B, Covers (shifted i) A B ∧ A.card+B.card = 24*k-1 := by
  sorry

theorem shifted_matching {k : ℕ} (i : Fin k) :
    ∃ u v : Fin (24*k-1) → Fin (24*k),
      Function.Injective u ∧ Function.Injective v ∧ ∀ z, shifted i (u z) (v z) := by
  sorry

theorem shifted_cover {k : ℕ} (i : Fin k) :
    CoverNumber (shifted i) (24*k-1) := by
  sorry

theorem band_connected {n : ℕ} (E : BiGraph (Fin n) (Fin n)) (hn : 0 < n)
    (left : ∀ x j : Fin n, j.val ≤ x.val → x.val ≤ j.val+2 → j.val+1 ≤ x.val ∨ x.val = 0 →
      E x j)
    (last : ∀ x : Fin n, x.val+1 = n → E x x) : Connected E := by
  sorry

theorem stair_connected {k : ℕ} (hk : 0 < k) : Connected (stair k) := by
  sorry

theorem shifted_connected {k : ℕ} (i : Fin k) : Connected (shifted i) := by
  sorry

theorem ports_disjoint {k : ℕ} (column : Bool) :
    Function.Injective (fun t : Fin k × Fin 4 => point t.1 column t.2) := by
  sorry

theorem point_bounds {k : ℕ} (i : Fin k) (column : Bool) (h : Fin 4) :
    point i column h < 24*k := by
  sorry

theorem padding_bounds {k : ℕ} (column : Bool) (h : Fin 4) (j : Fin k) :
    pad column h j < 24*k := by
  sorry

theorem padding_disjoint {k : ℕ} (i j : Fin k) (s t : Bool) (u v : Fin 4) :
    pad s u j ≠ point i t v := by
  sorry

theorem front_injective {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (b : Bool) :
    Function.Injective (front i s h b) := by
  sorry

theorem padding_near {k : ℕ} (i j : Fin k) (s : Bool) (h : Fin 4) :
    near (stairL k) (stairR k) s (point i s h) (pad s h j) := by
  sorry

theorem switch_difference {k : ℕ} (i : Fin k) (x y : ℕ) :
    (near (stairL k) (stairR k) false x y ∧
        ¬ near (shiftL k i.val) (shiftR k i.val) false x y ↔
      ∃ h, x = point i false h ∧ y = point i true h) ∧
    (near (shiftL k i.val) (shiftR k i.val) false x y ∧
        ¬ near (stairL k) (stairR k) false x y ↔
      ∃ h, x = point i false h ∧ y = point i true (h+1)) := by
  sorry

theorem port_changes {k : ℕ} (i : Fin k) (s : Bool) (x y : ℕ) :
    (near (stairL k) (stairR k) s x y ∧
        ¬ near (shiftL k i.val) (shiftR k i.val) s x y ↔
      ∃ h, x = point i s h ∧ y = front i s h false none) ∧
    (near (shiftL k i.val) (shiftR k i.val) s x y ∧
        ¬ near (stairL k) (stairR k) s x y ↔
      ∃ h, x = point i s h ∧ y = front i s h true none) := by
  sorry

theorem untouched {k : ℕ} (i : Fin k) (s : Bool) (x y : ℕ)
    (h : ∀ u, x ≠ point i s u) :
    near (stairL k) (stairR k) s x y ↔ near (shiftL k i.val) (shiftR k i.val) s x y := by
  sorry

theorem port_neighbors {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (y : ℕ) :
    (near (stairL k) (stairR k) s (point i s h) y ∧
        ¬ near (shiftL k i.val) (shiftR k i.val) s (point i s h) y ↔
      y = front i s h false none) ∧
    (near (shiftL k i.val) (shiftR k i.val) s (point i s h) y ∧
        ¬ near (stairL k) (stairR k) s (point i s h) y ↔
      y = front i s h true none) := by
  sorry

theorem front_neighbors {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (j : Option (Fin k)) :
    near (stairL k) (stairR k) s (point i s h) (front i s h false j) ∧
    near (shiftL k i.val) (shiftR k i.val) s (point i s h) (front i s h true j) := by
  sorry

theorem same_remainder {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (y : ℕ) :
    rest (stairL k) (stairR k) i s h false y ↔
      rest (shiftL k i.val) (shiftR k i.val) i s h true y := by
  sorry

theorem missed_change {k : ℕ} (D : Scan k) (σ : Layout k) (i : Fin k)
    (h : (i,none) ∉ trail σ D) :
    scanValue σ none D = scanValue σ (some i) D := by
  sorry

theorem exchange_involutive {k : ℕ} (i : Fin k) (u : Token k) :
    Function.Involutive (exchange i u) := by
  sorry

theorem exchange_hit {k : ℕ} (D : Scan k) (σ : Layout k) (i : Fin k) (u : Token k)
    (hit : (i,none) ∈ trail σ D) :
    (i,u) ∈ trail σ D ∨ (i,u) ∈ trail (exchange i u σ) D := by
  sorry

theorem exchange_bound {k : ℕ} (D : Scan k) (i : Fin k) (u : Token k) :
    (∑ σ : Layout k, seen D σ i none) ≤ 2 * ∑ σ : Layout k, seen D σ i u := by
  sorry

theorem exchange_row {k : ℕ} (D : Scan k) (i : Fin k) :
    ((k:ℝ)+2) * (∑ σ : Layout k, seen D σ i none) ≤
      2 * ∑ σ : Layout k, ∑ u : Token k, seen D σ i u := by
  sorry

theorem trail_bound {k : ℕ} (D : Scan k) (σ : Layout k) :
    (∑ i : Fin k, ∑ u : Token k, seen D σ i u) ≤ ((trail σ D).length : ℝ) := by
  sorry

theorem layout_bound {k : ℕ} (D : Scan k) :
    ((k:ℝ)+2) * (∑ σ : Layout k, ∑ i, seen D σ i none) ≤
      2 * ∑ σ : Layout k, ((trail σ D).length : ℝ) := by
  sorry

theorem required_hit {k : ℕ} {S : Type*} [Fintype S] (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1) (D : S → Scan k)
    (ε : ℝ) (σ : Layout k) (i : Fin k)
    (h : scanError weight D σ none (24*k) ≤ ε)
    (g : scanError weight D σ (some i) (24*k-1) ≤ ε) :
    1-2*ε ≤ ∑ s, weight s * seen (D s) σ i none := by
  sorry

theorem permutation_average {k : ℕ} {S : Type*} [Fintype S] (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1) (D : S → Scan k)
    (ε : ℝ) (h : ∀ σ, scanError weight D σ none (24*k) ≤ ε)
    (g : ∀ σ i, scanError weight D σ (some i) (24*k-1) ≤ ε) :
    Fintype.card (Layout k) * ((1-2*ε)*k*(k+2)) ≤
      2 * ∑ σ, scanCost weight D σ := by
  sorry

theorem hidden_randomized {k : ℕ} {S : Type*} [Fintype S] (weight : S → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1) (D : S → Scan k)
    (ε : ℝ) (h : ∀ σ, scanError weight D σ none (24*k) ≤ ε)
    (g : ∀ σ i, scanError weight D σ (some i) (24*k-1) ≤ ε) :
    ∃ σ, (1-2*ε)*k*(k+2)/2 ≤ scanCost weight D σ := by
  sorry

theorem hidden_deterministic {k : ℕ} (D : Scan k)
    (h : ∀ σ, scanValue σ none D = 24*k)
    (g : ∀ σ i, scanValue σ (some i) D = 24*k-1) :
    ∃ σ, (k:ℝ)*(k+2)/2 ≤ ((trail σ D).length : ℝ) := by
  sorry

theorem hidden_certificate {k : ℕ} (hk : 0 < k) :
    Connected (stair k) ∧ Biconvex (stair k) ∧ CoverNumber (stair k) (24*k) ∧
    ∀ i : Fin k, Connected (shifted i) ∧ Biconvex (shifted i) ∧
      CoverNumber (shifted i) (24*k-1) ∧
      ∀ s h, Function.Injective (front i s h false) ∧ Function.Injective (front i s h true) ∧
        (∀ j, near (stairL k) (stairR k) s (point i s h) (front i s h false j) ∧
          near (shiftL k i.val) (shiftR k i.val) s (point i s h) (front i s h true j)) ∧
        ∀ y, rest (stairL k) (stairR k) i s h false y ↔
          rest (shiftL k i.val) (shiftR k i.val) i s h true y := by
  sorry

theorem list_cover_lower {k : ℕ} (hk : 0 < k) {S : Type*} [Fintype S]
    (weight : S → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (D : S → Scan k) (ε : ℝ)
    (h : ∀ σ, expectation weight (fun s =>
      bit (¬ CoverNumber (stair k) (scanValue σ none (D s)))) ≤ ε)
    (g : ∀ σ i, expectation weight (fun s =>
      bit (¬ CoverNumber (shifted i) (scanValue σ (some i) (D s)))) ≤ ε) :
    ∃ σ, (1-2*ε)*k*(k+2)/2 ≤ scanCost weight D σ := by
  sorry

end BiconvexInputChallenge
