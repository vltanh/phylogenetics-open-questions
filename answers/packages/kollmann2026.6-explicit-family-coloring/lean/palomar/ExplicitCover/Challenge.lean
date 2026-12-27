module

public import ExplicitCover.Defs

set_option autoImplicit false

@[expose] public section

namespace ExplicitCoverChallenge
open ExplicitCover Finset ExplicitCover.Raw ExplicitCover.Tree

theorem shortest (T : Tree) (ht : T.labels.Nodup) (S : List Pick) :
    (Minimal T S ↔ CPS T.leaves S ∧ S.length + 1 = T.leaves.card ∧
      ∃ y, T.reduce S = tip y) ∧
    (Minimal T S → TreeChildSequence S) ∧
    (∀ y, T.reduce S = tip y → T.leaves.card ≤ S.length + 1) := by
  sorry

theorem canonical_profile (T : Tree) (ht : T.labels.Nodup) (o : Orientation) :
    Minimal T (T.canonical o) ∧
    ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T (T.canonical o) A survival ↔ Extends o (T.profile A survival) := by
  sorry

theorem minimal_profile (T : Tree) (ht : T.labels.Nodup) (S : List Pick)
    (hs : Minimal T S) :
    ∃ o : Orientation, ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T S A survival ↔ Extends o (T.profile A survival) := by
  sorry

theorem mixed_requests {α : Type} (T : Tree) (ht : T.labels.Nodup) (F : Finset α)
    (sets : α → Finset ℕ) (mode : α → Bool) (hf : ∀ a ∈ F, Target T (sets a)) (k : ℕ) :
    Requests T F sets mode k ↔ Coloring F
      (fun a b => Opposed (T.profile (sets a) (mode a)) (T.profile (sets b) (mode b))) k := by
  sorry

theorem coverable_iff_colorable (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (k : ℕ) :
    Coverable T F k ↔ Coloring F (Conflict T) k := by
  sorry

theorem sparse_cover (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A)
    (choose : Position → Bool → Finset ℕ)
    (hchoose : ∀ p s, (Bucket T F p s).Nonempty → choose p s ∈ Bucket T F p s) :
    Coverable T F 2 ↔ Coloring F (SparseConflict T choose) 2 := by
  sorry

theorem two_coloring_sparsification (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A)
    (choose : Position → Bool → Finset ℕ)
    (hchoose : ∀ p s, (Bucket T F p s).Nonempty → choose p s ∈ Bucket T F p s) :
    Coloring F (SparseConflict T choose) 2 ↔ Coloring F (Conflict T) 2 := by
  sorry

theorem pair_matching (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (k : ℕ) : Coverable T F k ↔ Pairs.Slots T F k := by
  sorry

theorem table_states (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hp : ∀ A ∈ F, A.card = 2) (m : Finset ℕ → Bool)
    (k : ℕ) (z v : Fin k → ℕ) (d : Pairs.table F m z T v) :
    ∀ i, v i ∈ T.leaves := by
  sorry

theorem table (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (m : Finset ℕ → Bool) (k : ℕ) :
    Requests T F id m k ↔ ∃ z : Fin k → ℕ, (∀ i, z i ∈ T.leaves) ∧ Pairs.table F m z T z := by
  sorry

theorem boundary_table (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (m : Finset ℕ → Bool) (k : ℕ) :
    Requests T F id m k ↔ ∃ s : Pairs.Names k, Pairs.compact F m T (fun _ => True) s := by
  sorry

theorem permute (T : Tree) (F : Finset (Finset ℕ)) (m : Finset ℕ → Bool)
    (k : ℕ) (q : Pairs.Marks k) (s : Pairs.Names k) (e : Equiv.Perm (Fin k))
    (h : Pairs.compact F m T q s) :
    Pairs.compact F m T (fun i => q (e i)) (fun i => s (e i)) := by
  sorry

theorem reserve (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (m : Finset ℕ → Bool) (k : ℕ) :
    Requests T F id m k ↔ ∃ (d : ℕ → ℕ) (r : Fin k → ℕ),
      Pairs.roster F m d T r ∧ ∀ x ∈ T.leaves, d x ≤ Nat.card {i // r i = x} := by
  sorry

theorem double {α : Type} (C S : Finset α) (sub : S ⊆ C) (p : α → ℚ)
    (loss : α → Bool) (range : ∀ i ∈ C, 0 ≤ p i ∧ p i ≤ 1)
    (round : ∀ i ∈ C, (loss i = true → 1 ≤ 2 * p i) ∧
      (loss i = false → 2 * p i ≤ 1))
    (k m d g f : ℚ) (deg : m = C.card) (free : 0 ≤ f)
    (space : g + f + m ≤ k) (survival : (∑ i ∈ S, (1 - p i)) ≤ d) :
    let u := 2 * f + (∑ i ∈ C, (2 * p i - if loss i then 1 else 0))
    0 ≤ u ∧ 2 * g + u + m ≤ 2 * k ∧
      ((S.filter fun i => loss i = false).card : ℚ) ≤ 2 * d := by
  sorry

theorem integral {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (slots : ι → Finset β) (w : ι → β → ℚ) (pos : ∀ i j, 0 ≤ w i j)
    (allowed : ∀ i j, j ∉ slots i → w i j = 0)
    (jobs : ∀ i, ∑ j, w i j = 1) (space : ∀ j, ∑ i, w i j ≤ 1) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i, f i ∈ slots i := by
  sorry

theorem fan (T : Tree) (ht : T.labels.Nodup) (x : ℕ) (hx : x ∈ T.leaves)
    (Y : Finset ℕ) :
    (∃ o : Orientation, (T.canonicalFrom [] o).2 = x ∧
     ∀ y ∈ Y ∩ T.leaves, Extends o (T.profile {x,y} true)) ↔ Stars.separate x Y T := by
  sorry

theorem subdivided (n : ℕ) (E : List Pick) (h : ValidGraph (range n) E) :
    (Stars.blocks n n).labels.Nodup ∧
      ∀ A ∈ Stars.edges E, Target (Stars.blocks n n) A ∧ A.card = 2 := by
  sorry

theorem survival_pairs (n k : ℕ) (E : List Pick) (h : ValidGraph (range n) E) :
    Requests (Stars.blocks n n) (Stars.edges E) id (fun _ => true) (k + E.length) ↔
      Stars.VertexCover (range n) E k := by
  sorry

theorem references (E : List Pick) (h : ℕ) :
    (combTree E).labels.Nodup ∧ (combTree E).leaves.card = 2 * E.length + 1 ∧
    (perfectFrom h 0).labels.Nodup ∧ (perfectFrom h 0).leaves.card = 4 * 2^h := by
  sorry

theorem comb_target_size (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (v : ℕ) (hv : v ∈ V) :
    Target (combTree E) (combTarget E v) ∧ 0 ∈ combTarget E v ∧
    (combTarget E v).card = 1 + (E.filter fun e => e.1 == v || e.2 == v).length := by
  sorry

theorem comb_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (k : ℕ) :
    (∀ u ∈ V, ∀ v ∈ V, Conflict (combTree E) (combTarget E u) (combTarget E v) ↔
      GraphAdj E u v) ∧
    (Coverable (combTree E) (V.image (combTarget E)) k ↔ Coloring V (GraphAdj E) k) := by
  sorry

theorem perfect_target (V : Finset ℕ) (E : List Pick) (hg : ValidGraph V E)
    (h : ℕ) (hp : E.length ≤ 2^h) (v : ℕ) :
    Target (perfectFrom h 0) (perfectTarget h E v) ∧
      (perfectTarget h E v).card = 2^h + (E.filter fun e => e.1 == v || e.2 == v).length := by
  sorry

theorem perfect_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (h k : ℕ) (hp : E.length ≤ 2^h) :
    (∀ u ∈ V, ∀ v ∈ V,
      Conflict (perfectFrom h 0) (perfectTarget h E u) (perfectTarget h E v) ↔
        GraphAdj E u v) ∧
    (Coverable (perfectFrom h 0) (V.image (perfectTarget h E)) k ↔
      Coloring V (GraphAdj E) k) := by
  sorry

theorem chain_labels (k : ℕ) :
    ∃ code : Finset ℕ → ℕ, (∀ A ⊆ range k, code A < middle k) ∧
      ∀ A ⊆ range k, ∀ B ⊆ range k, code A = code B → A ⊆ B ∨ B ⊆ A := by
  sorry

theorem middle_sets (k : ℕ) :
    k ≤ middle k ∧ ∃ key : ℕ → Finset ℕ,
      (∀ i < middle k, key i ⊆ range k) ∧
      ∀ i < middle k, ∀ j < middle k, key i ⊆ key j → i = j := by
  sorry

theorem dart_color (V : Finset ℕ) (E : List Pick) (hg : ValidGraph V E) (k : ℕ) :
    Coloring (darts E) meets k ↔ Coloring V (GraphAdj E) (middle k) := by
  sorry

theorem middle_lower (k : ℕ) (hk : 3 ≤ k) :
    3 ≤ middle k ∧ middle 3 = 3 := by
  sorry

theorem triple_size (n : ℕ) (a : Pick) (l : a.1 < n) (r : a.2 < n) :
    (tripleTree n).labels.Nodup ∧ (tripleTree n).leaves.card = 2*n+1 ∧
    Target (tripleTree n) (triple a) ∧ 0 ∈ triple a ∧ (triple a).card = 3 := by
  sorry

theorem triple_modes (n k : ℕ) (E : List Pick) (hg : ValidGraph (range n) E)
    (mode : Pick → Bool) :
    Requests (tripleTree n) (darts E) triple mode k ↔ Coloring (range n) (GraphAdj E) (middle k) := by
  sorry

theorem triple_reduction (n k : ℕ) (E : List Pick) (hg : ValidGraph (range n) E) :
    Coverable (tripleTree n) ((darts E).image triple) k ↔
      Coloring (range n) (GraphAdj E) (middle k) := by
  sorry

theorem three (n : ℕ) (E : List Pick) (hg : ValidGraph (range n) E) :
    Coverable (tripleTree n) ((darts E).image triple) 3 ↔ Coloring (range n) (GraphAdj E) 3 := by
  sorry

theorem certificate {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) (h : N.Entries F f m t k) :
    ∃ C : Finset (List Pick), C.card ≤ min k F.card ∧
      (∀ S ∈ C, N.SequenceOK t S ∧ S.length ≤ N.arcs.card) ∧ N.serves F f m C := by
  sorry

theorem entry_search {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) :
    N.Entries F f m t k ↔ (N.options F f m t k).Nonempty := by
  sorry

theorem verify {α : Type} (N : Network) (h : N.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, (f i).Binary) (m : α → Bool) (t : Bool) (k : ℕ) (C : Finset (List Pick)) :
    N.verify F f m t k C = true ↔ C ∈ N.options F f m t k := by
  sorry

theorem search {α : Type} (N : Network) (h : N.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, (f i).Binary) (m : α → Bool) (t : Bool) (k : ℕ) :
    N.search F f m t k = true ↔ N.Entries F f m t k := by
  sorry

theorem play (N : Network) (h : N.Rooted) (p : Pick) (e : Pick)
    (c : N.cut p = some e) :
    (N.trim e).Moves (N.play p) ∧ (N.play p).Stable ∧ (N.play p).Rooted ∧
    ∀ Q, (N.trim e).Moves Q → Q.Stable → Q = N.play p := by
  sorry

theorem general_certificate {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) :
    N.General F f m t k ↔
    ∃ C : Finset (List Pick), C.card ≤ min k F.card ∧
      (∀ S ∈ C, N.AllowedRow t S ∧ S.length ≤ N.arcs.card) ∧
      ∀ i ∈ F, ∃ S ∈ C, N.Hit (f i) S (m i) := by
  sorry

theorem general_verify {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) (C : Finset (List Pick)) :
    N.verify F f m t k C = true ↔ C.card ≤ min k F.card ∧
      (∀ S ∈ C, N.AllowedRow t S) ∧ ∀ i ∈ F, ∃ S ∈ C, N.Hit (f i) S (m i) := by
  sorry

theorem general_search {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) :
    N.search F f m t k = true ↔ N.General F f m t k := by
  sorry

theorem specialize {α : Type} (N : Network) (h : N.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, (f i).Binary) (m : α → Bool) (t : Bool) (k : ℕ) :
    N.General F f m t k ↔ N.Entries F f m t k := by
  sorry

theorem drawing {α : Type} (T : Tree) (ht : T.labels.Nodup)
    (W : Finset ℕ) (d : Disjoint W T.leaves) (F : Finset α) (a : α → Finset ℕ)
    (h : ∀ i ∈ F, Target T (a i)) :
    ∃ G : Network, Network.Represents T G ∧ Disjoint W G.nodes ∧ G.Tree ∧ G.Normal ∧
      ∃ f : α → Network, ∀ i ∈ F, Network.Decorates T G (a i) (f i) ∧ Subnetwork G (f i) := by
  sorry

theorem graph_rows (T : Tree) (G : Network) (b : Network.Represents T G)
    (A : Finset ℕ) (M : Network) (u : Network.Decorates T G A M)
    (S : List Pick) (s t : Bool) :
    (Minimal T S ↔ G.SequenceOK t S) ∧
      (Minimal T S → (Covers T S A s ↔ Reduced G M S s)) := by
  sorry

theorem graph_tree {α : Type} (T : Tree) (G : Network) (b : Network.Represents T G)
    (F : Finset α) (a : α → Finset ℕ) (f : α → Network)
    (h : ∀ i ∈ F, Network.Decorates T G (a i) (f i)) (m : α → Bool) (t : Bool) (k : ℕ) :
    G.Entries F f m t k ↔ Requests T F a m k := by
  sorry

theorem graft {α : Type} (B G : Network) (x : ℕ) (h : B.Link x G)
    (b : B.Binary) (g : G.Binary) (ne : B.arcs ≠ ∅) (F : Finset α)
    (f : α → Network) (d : ∀ i ∈ F, G.Display (f i)) (m : α → Bool)
    (t : Bool) (w : ∃ O, B.SequenceOK t O) (k : ℕ) :
    (B.fill x G).Entries F (fun i => B.fill x (f i)) m t k ↔
    G.Entries F f (fun _ => true) t k := by
  sorry

theorem inside {α : Type} (B G : Network) (x : ℕ) (h : B.Link x G)
    (b : B.Binary) (g : G.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, G.Display (f i)) (t : Bool) (w : ∃ O, B.SequenceOK t O) (k : ℕ) :
    (B.fill x G).Entries F f (fun _ => false) t k ↔
    G.Entries F f (fun _ => false) t k := by
  sorry

theorem classes (B H : Network) (x : ℕ) (h : B.Link x H)
    (b : B.Binary) (g : H.Tree) :
    (B.fill x H).Binary ∧ (B.fill x H).reticulations = B.reticulations ∧
    (B.TreeChild → (B.fill x H).TreeChild) ∧ (B.Normal → (B.fill x H).Normal) := by
  sorry

theorem network (n : ℕ) (E : List Pick) (hg : ValidGraph (range n) E)
    (B : Network) (x : ℕ) (b : B.Binary) (ne : B.arcs ≠ ∅)
    (d : B.clean x (tripleTree n)) :
    ∃ G : Network, Network.Represents (tripleTree n) G ∧ B.Link x G ∧
      (B.fill x G).Binary ∧ (B.fill x G).reticulations = B.reticulations ∧
      (B.Normal → (B.fill x G).Normal) ∧ (B.TreeChild → (B.fill x G).TreeChild) ∧
      ∃ f : Pick → Network,
        (∀ i ∈ darts E, Network.Decorates (tripleTree n) G (triple i) (f i) ∧
          (f i).Tree ∧ Subnetwork (B.fill x G) (f i) ∧
          Subnetwork (B.fill x G) (B.fill x (f i)) ∧
          (B.fill x (f i)).reticulations = B.reticulations ∧
          (B.Normal → (B.fill x (f i)).Normal) ∧
          (B.TreeChild → (B.fill x (f i)).TreeChild)) ∧
        ∀ t : Bool, (∃ O, B.SequenceOK t O) → ∀ k : ℕ,
          ((B.fill x G).Entries (darts E) f (fun _ => false) t k ↔
           Coloring (range n) (GraphAdj E) (middle k)) ∧
          (∀ m : Pick → Bool,
            (B.fill x G).Entries (darts E) (fun i => B.fill x (f i)) m t k ↔
              Coloring (range n) (GraphAdj E) (middle k)) := by
  sorry

theorem diamond (W : Finset ℕ) :
    ∃ B : Network, B.Normal ∧ B.reticulations.card = 1 ∧ B.leaves.card = 3 ∧
      B.arcs ≠ ∅ ∧ Disjoint B.nodes W ∧ ∃ O, B.SequenceOK true O := by
  sorry

theorem normal_cases (n : ℕ) (E : List Pick) (hg : ValidGraph (range n) E) :
    ∃ (N : Network) (f g : Pick → Network),
      N.Normal ∧ N.reticulations.card = 1 ∧
      (∀ i ∈ darts E, Subnetwork N (f i) ∧ (f i).Tree ∧ (f i).leaves.card = 3 ∧
        Subnetwork N (g i) ∧ (g i).Normal ∧ (g i).leaves.card = 5 ∧
        (g i).reticulations = N.reticulations) ∧
      ∀ (t : Bool) (k : ℕ),
        (N.Entries (darts E) f (fun _ => false) t k ↔ Coloring (range n) (GraphAdj E) (middle k)) ∧
        (∀ m : Pick → Bool, N.Entries (darts E) g m t k ↔
          Coloring (range n) (GraphAdj E) (middle k)) := by
  sorry

end ExplicitCoverChallenge
