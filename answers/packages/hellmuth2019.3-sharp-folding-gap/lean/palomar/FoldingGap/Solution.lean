module

public import FoldingGap

@[expose] public section

namespace FoldingGapChallenge
open FoldingGap Finset FoldingGap.Gene FoldingGap.Figure
open scoped Classical BigOperators

theorem ancestors {I V S : Type} {T : Gene I S} {N : FoldingGap.Graph V S} {f : Placement I V} {i j : I}
    (recn : Fits T N f) (valid : Multi N) (p : Relation.TransGen T.step i j) :
    Ordered T N f i j := by
  exact FoldingGap.Fits.ancestors recn valid p

theorem descends {I V S : Type} {T : Gene I S} {N : FoldingGap.Graph V S} {f : Placement I V} {i j : I}
    (recn : Fits T N f) (valid : Multi N)
    (p : Relation.ReflTransGen T.step i j) {a : S} (h : a ∈ T.buds j) :
    Reach N (f.head i) (N.leaf a) ∧ (T.spec i → f.head i ≠ N.leaf a) := by
  exact FoldingGap.Fits.descends recn valid p h

theorem before {I S : Type} [Fintype I] [Fintype S] {T : Gene I S} {a : S} (ok : T.Good) {i : I} :
    Relation.ReflTransGen T.rawStep (.node i) (.tip a) ↔ a ∈ T.colors i := by
  exact FoldingGap.Gene.Good.before ok

theorem region {I S : Type} [Fintype I] [Fintype S] {T : Gene I S} (ok : T.Good) (a : S) (v : Raw I S) :
    T.mono a v ↔
      match v with
      | .node i => T.colors i = {a}
      | .joint b => b = a ∧ 2 ≤ T.copies a
      | _ => False := by
  exact FoldingGap.Gene.Good.region ok a v

theorem direct_or_boundary {I S : Type} [Fintype I] [Fintype S] {T : Gene I S} (ok : T.Good) (a : S)
    (v : Raw I S) :
    T.endParent a v ↔ ∃ i, v = .node i ∧ T.Mixed i ∧ T.port i a := by
  exact FoldingGap.Gene.Good.direct_or_boundary ok a v

theorem direct_solution {I S : Type} [Fintype I] [Fintype S] {T : Gene I S} (g : T.Good) (w : T.well) :
    Valid T.network ∧ Terminal T.network ∧ Reconciles T T.network ∧
      hybrids T.network = T.merged.card ∧
      excess T.network + Fintype.card S = T.incidence ∧
      trees T.network = (univ.filter T.Mixed).card ∧
      costs T.network ≤ ceilingCost (Fintype.card S) T.genes := by
  exact FoldingGap.direct_solution g w

theorem preimage_lower {I V S : Type} [Fintype I] [Fintype V] [Fintype S]
    {T : Gene I S} {N : FoldingGap.Graph V S} (ok : Valid N) (g : T.Good) (m : Matches T.network N) :
    Fintype.card S + excess N ≤ T.genes := by
  exact FoldingGap.preimage_lower ok g m

theorem reconstruction {V S : Type} [Fintype V] [Fintype S] {N : FoldingGap.Graph V S} (ok : Valid N) :
    (outputs N ↔ Terminal N) ∧ (Terminal N →
      ok.openTree.Good ∧ ok.openTree.well ∧ Matches ok.openTree.network N ∧
      ok.openTree.genes = Fintype.card S + excess N ∧ Reconciles ok.openTree N) := by
  exact FoldingGap.reconstruction ok

theorem preimage_spectrum {V S : Type} [Fintype V] [Fintype S] {N : FoldingGap.Graph V S} (ok : Valid N)
    (g : ℕ) :
    (∃ (J : Type) (_ : Fintype J) (T : Gene J S), T.Good ∧ T.well ∧
      Matches T.network N ∧ T.genes = g) ↔ Terminal N ∧ Fintype.card S + excess N ≤ g := by
  exact FoldingGap.preimage_spectrum ok g

theorem side_iff_switching {V S : Type} {N : FoldingGap.Graph V S} {z : V} {F : V → Prop} (ok : Multi N) :
    Side N z F ↔ z ≠ N.root ∧ ∃ A, Switching N A ∧
      ∀ v, F v ↔ Relation.ReflTransGen A z v := by
  exact FoldingGap.side_iff_switching ok

theorem shows_iff_subdivision {V S : Type} {N : FoldingGap.Graph V S} (ok : Multi N) (a b c : S) :
    Shows N a b c ↔ Subdivision N a b c := by
  exact FoldingGap.shows_iff_subdivision ok a b c

theorem cluster_iff {I S : Type} [Fintype I] [Fintype S] {T : Gene I S} (ok : T.Good) (C : Finset S)
    (nontrivial : 2 ≤ C.card) :
    Cluster T.network C ↔
      ∃ i, C ⊆ T.colors i ∧ ∀ a, a ∉ C → T.outside i a := by
  exact FoldingGap.Gene.Good.cluster_iff ok C nontrivial

theorem shows_iff {I S : Type} [Fintype I] [Fintype S] {T : Gene I S} (ok : T.Good) (a b c : S) :
    Shows T.network a b c ↔ T.triple a b c := by
  exact FoldingGap.Gene.Good.shows_iff ok a b c

theorem covers {I S : Type} [Fintype I] [Fintype S] {T : Gene I S}
    (ok : T.Good) : Covers T T.network := by
  exact FoldingGap.Gene.Good.covers ok

theorem counted_vertices {V S : Type} [Fintype V] [Fintype S] {N : FoldingGap.Graph V S} (ok : Multi N) :
    Fintype.card V = 1 + Fintype.card S + trees N + hybrids N := by
  exact FoldingGap.Valid.counted_vertices ok

theorem counted_arcs {V S : Type} [Fintype V] {N : FoldingGap.Graph V S} (ok : Multi N) :
    arcCount N + 1 = Fintype.card V + excess N := by
  exact FoldingGap.Valid.counted_arcs ok

theorem mass {V S : Type} [Fintype V] (N : FoldingGap.Graph V S) : hybrids N ≤ excess N := by
  exact FoldingGap.Valid.mass N

theorem upper_level {V S : Type} [Fintype V] (N : FoldingGap.Graph V S) : level N ≤ hybrids N := by
  exact FoldingGap.Valid.upper_level N

theorem has_block {V S : Type} [Fintype V] (N : FoldingGap.Graph V S)
    (pos : 1 ≤ hybrids N) : 1 ≤ level N := by
  exact FoldingGap.Valid.has_block N pos

theorem floor {I V S : Type} [Fintype I] [Fintype V] [Fintype S] {T : Gene I S} {N : FoldingGap.Graph V S}
    (ok : Multi N) (g : T.Good) (well : T.well) (p : Bool)
    {m : Mode} (yes : p = true → Necessary m T) (q : Admits m T N) :
    floorCost (Fintype.card S) p ≤ costs N := by
  exact FoldingGap.Multi.floor ok g well p yes q

theorem finite_basis (s : Set Costs) :
    ∃ u : Set Costs, u.Finite ∧ u ⊆ s ∧
      (∀ x ∈ s, ∃ y ∈ u, y ≤ x) ∧
      (∀ y ∈ u, ∀ x ∈ s, x ≤ y → y = x) := by
  exact FoldingGap.finite_basis s

theorem optimum_exists {I S : Type} [Fintype I] [Fintype S]
    {T : Gene I S} (g : T.Good) (well : T.well) (m : Mode) (c : Costs → ℝ)
    (inc : ∀ x y : Costs, x ≤ y → c x ≤ c y) :
    ∃ (V : Type) (_ : Fintype V) (N : FoldingGap.Graph V S), Optimal m c T N := by
  exact FoldingGap.optimum_exists g well m c inc

theorem ceiling (b : Span) : costs b.comb.network = ceilingCost b.s b.g := by
  exact FoldingGap.Span.ceiling b

theorem star_cut {I V S : Type} {T : Gene I S} {N : FoldingGap.Graph V S} {f : Placement I V} {i : I}
    [Fintype V] (fit : Fits T N f) (ok : Valid N) (sp : T.spec i)
    {u : V} (child : imageOfChild T N f i u)
    (cross : ∀ x, imageOfChild T N f i x → meets N x u) : 1 ≤ hybrids N := by
  exact FoldingGap.Fits.star_cut fit ok sp child cross

theorem forced (b : Span) (h : b.pos = true) : NoTree b.comb := by
  exact FoldingGap.Span.forced b h

theorem no_information (b : Span) (a x y : b.Label) :
    ¬ b.comb.informative a x y := by
  exact FoldingGap.Span.no_information b a x y

theorem exact (b : Span) (m : Mode) :
    Admissible m b b.comb ∧ b.comb.full ∧ costs b.comb.network = ceilingCost b.s b.g ∧
    Admits m b.comb b.tiny.network ∧
    costs b.tiny.network = floorCost b.s b.pos := by
  exact FoldingGap.Span.exact b m

theorem budgets {I S : Type} [Fintype I] [Fintype S] {T : Gene I S} (m : Mode) (h : T.Good)
    (well : T.well) :
    Fintype.card S ≤ T.genes ∧ (Necessary m T → Fintype.card S < T.genes) := by
  exact FoldingGap.budgets m h well

theorem extremes {I V S : Type} [Fintype I] [Fintype V] [Fintype S]
    {T : Gene I S} {N : FoldingGap.Graph V S} {b : Span} {mode : Mode} (h : Admissible mode b T)
    (ok : Admits mode T N) :
    floorCost b.s b.pos ≤ costs N ∧ costs T.network ≤ ceilingCost b.s b.g := by
  exact FoldingGap.Admissible.extremes h ok

theorem exact_additive (m : Mode) (b : Span) (c : Costs → ℝ)
    (inc : ∀ x y : Costs, x ≤ y → c x ≤ c y) : IsGreatest (penalties m b c (· - ·))
    (c (ceilingCost b.s b.g) - c (floorCost b.s b.pos)) := by
  exact FoldingGap.exact_additive m b c inc

theorem exact_ratio (m : Mode) (b : Span) (c : Costs → ℝ)
    (inc : ∀ x y : Costs, x ≤ y → c x ≤ c y) (pos : 0 < c (floorCost b.s b.pos)) :
    IsGreatest (penalties m b c (· / ·))
      (c (ceilingCost b.s b.g) / c (floorCost b.s b.pos)) := by
  exact FoldingGap.exact_ratio m b c inc pos

theorem terminal_factor {V W S : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype S]
    (F : FoldingGap.Graph V S) (N : FoldingGap.Graph W S) (hf : Valid F) (ht : Terminal F)
    (hp : 1 ≤ hybridCount N) :
    hybridCount F ≤ Fintype.card S * hybridCount N ∧
      hybridCount F - hybridCount N ≤ Fintype.card S - 1 := by
  exact FoldingGap.terminal_factor F N hf ht hp

theorem sharp_terminal_gap (k : ℕ) :
    Fintype.card (Species k) = k+3 ∧
    WellBehaved (copyTree k false) ∧ WellBehaved (copyTree k true) ∧
    (∀ s, (leaves (copyTree k false) ++ leaves (copyTree k true)).count s = 2) ∧
    Valid (folded k) ∧ Binary (folded k) ∧ Terminal (folded k) ∧
    PairReconciles (folded k) (copyTree k false) (copyTree k true) ∧
    hybridCount (folded k) = k+3 ∧
    Valid (witness k) ∧ Binary (witness k) ∧
    PairReconciles (witness k) (copyTree k false) (copyTree k true) ∧
    hybridCount (witness k) = 1 ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W] (N : FoldingGap.Graph W (Species k)),
      Valid N → PairReconciles N (copyTree k false) (copyTree k true) → 1 ≤ hybridCount N) ∧
    hybridCount (folded k) - hybridCount (witness k) = k+2 := by
  exact FoldingGap.sharp_terminal_gap k

theorem folded_family (k : ℕ) :
    reads (folded k) (.node (copyTree k false) (copyTree k true)) (folded k).top ∧
    Terminal (witness k) ∧ (∀ i, disjointCopies (copyTree k i)) ∧
    (∀ g : Valid (folded k), Matches g.openTree.network (folded k)) ∧
    (∀ {V : Type} [Fintype V] (N : FoldingGap.Graph V (Species k)),
      Multi N → PairReconciles N (copyTree k false) (copyTree k true) → 1 ≤ hybrids N) := by
  exact FoldingGap.folded_family k

theorem split_below {V S : Type} [Fintype V] {N : FoldingGap.Graph V S} (ok : Valid N) {x y z : V}
    (fork : Fork N z x y)
    (sides : ∀ u, u = x ∨ u = y → ∃ a b, a ≠ b ∧
      Reach N u (N.leaf a) ∧ Reach N u (N.leaf b)) : 3 ≤ trees N := by
  exact FoldingGap.Valid.split_below ok fork sides

theorem parallel_split {V S : Type} [Fintype V] {N : FoldingGap.Graph V S} {z x y : V} (ok : Multi N)
    (f : Fork N z x y)
    (sides : ∀ t, t = x ∨ t = y → ∃ a b, a ≠ b ∧
      Reach N t (N.leaf a) ∧ Reach N t (N.leaf b)) :
    2 ≤ trees N ∧ (3 ≤ trees N ∨ 2 ≤ level N) := by
  exact FoldingGap.Multi.parallel_split ok f sides

theorem figure_six :
    input.Good ∧ input.well ∧ Valid input.network ∧ Reconciles input input.network ∧
    costs input.network = ⟨2,2,4,12,13,2⟩ ∧
    Valid host ∧ Terminal host ∧ Reconciles input host ∧ costs host = ⟨1,1,3,10,10,1⟩ ∧
    ∀ (V : Type) [Fintype V] (N : FoldingGap.Graph V Tax), Valid N → Reconciles input N →
      costs host ≤ costs N := by
  exact FoldingGap.Figure.figure_six

theorem frontier :
    Multi parallelHost ∧ Reconciles input parallelHost ∧ costs parallelHost = ⟨2,2,2,10,11,2⟩ ∧
    ∀ (V : Type) [Fintype V] (N : FoldingGap.Graph V Tax), Multi N → Reconciles input N →
      costs host ≤ costs N ∨ costs parallelHost ≤ costs N := by
  exact FoldingGap.Figure.frontier

theorem boundary {V S : Type} {N : FoldingGap.Graph V S} {r v : V} {U : V → Prop} (h : Region N r U)
    (ok : Multi N) (p : Boundary N v) :
    U v ↔ ∀ a, U (N.leaf a) := by
  exact FoldingGap.Region.boundary h ok p

theorem implications {V S : Type} {N : FoldingGap.Graph V S} {r : V} {U : V → Prop} (h : Region N r U)
    (ok : Multi N)
    {a b c : S} (ab : Shows N a b c) (bc : Shows N b c a) :
    (U (N.leaf a) ∧ U (N.leaf b) → U (N.leaf c)) ∧
    (U (N.leaf b) ∧ U (N.leaf c) → U (N.leaf a)) ∧
    (U (N.leaf a) ∧ U (N.leaf c) → U (N.leaf b)) := by
  exact FoldingGap.Region.implications h ok ab bc

theorem boundary_together {V S : Type} {N : FoldingGap.Graph V S} {u v : V} (ok : Multi N)
    (p : Boundary N u) (q : Boundary N v) :
    together N u v := by
  exact FoldingGap.Multi.boundary_together ok p q

theorem level_one_test {V S : Type} [Fintype V] {N : FoldingGap.Graph V S} {R : S → S → S → Prop}
    (ok : Multi N) (req : RealizesConflicts N R)
    (dense : Spans R) (few : level N ≤ 1) : ExactOne R := by
  exact FoldingGap.level_one_test ok req dense few

theorem display_optimum :
    Covers input input.network ∧ level input.network = 2 ∧ hybrids input.network = 2 ∧
    excess input.network = 2 ∧
    ∀ (W : Type) [Fintype W] (M : FoldingGap.Graph W Tax), Multi M → Covers input M →
      2 ≤ level M ∧ 2 ≤ hybrids M ∧ 2 ≤ excess M := by
  exact FoldingGap.Figure.display_optimum

theorem sample_count {V S : Type} [Fintype V] {N : FoldingGap.Graph V S} (ok : Multi N) [Fintype S]
    (distinct : ∀ a b : Option S, a ≠ b →
      ∃ z F, ProperSide N z F ∧ ¬ (F (anchored N a) ↔ F (anchored N b))) :
    Fintype.card S + 1 ≤ trees N + level N := by
  exact FoldingGap.Multi.sample_count ok distinct

theorem tiny_level {V : Type} [Fintype V] {N : FoldingGap.Graph V Tax} (ok : Multi N) (few : trees N ≤ 2)
    (recn : Reconciles input N)
    (showing : Covers input N) : 7 ≤ level N := by
  exact FoldingGap.Figure.tiny_level ok few recn showing

theorem small_exception {V : Type} [Fintype V] {N : FoldingGap.Graph V Tax} (ok : Multi N)
    (recn : Reconciles input N) (few : trees N ≤ 2) :
    ¬Valid N ∧ ¬Terminal N := by
  exact FoldingGap.Figure.small_exception ok recn few

theorem display_frontier :
    Valid wide ∧ Terminal wide ∧ Reconciles input wide ∧ Covers input wide ∧
      costs wide = ⟨3,3,3,12,14,3⟩ ∧ Multi thin ∧ Reconciles input thin ∧ Covers input thin ∧
      costs thin = ⟨7,7,2,15,21,7⟩ ∧
      ∀ (W : Type) [Fintype W]
    (M : FoldingGap.Graph W Tax), Multi M → Reconciles input M → Covers input M →
        costs input.network ≤ costs M ∨ costs wide ≤ costs M ∨
          (¬Valid M ∧ ¬Terminal M ∧ costs thin ≤ costs M) := by
  exact FoldingGap.Figure.display_frontier

theorem pareto_iff (m : Mode) (x : Costs) : Pareto m input x ↔ row m x := by
  exact FoldingGap.Figure.pareto_iff m x

theorem score_iff (m : Mode) (f : Costs → ℝ) (inc : ∀ a b, a ≤ b → f a ≤ f b) (u : ℝ) :
    IsLeast (f '' {x | Feasible m input x}) u ↔ IsLeast (f '' {x | row m x}) u := by
  exact FoldingGap.Figure.score_iff m f inc u

end FoldingGapChallenge
