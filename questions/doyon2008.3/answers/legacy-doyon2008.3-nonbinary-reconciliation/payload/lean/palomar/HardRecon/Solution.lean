import HardRecon.Main

/- Source-reviewed, uncompiled submission draft. -/
namespace HardReconChallenge
open HardRecon

theorem global_iff_local
    {C : Type*} (allow : Tree → C → Prop) (rel : C → C → Prop)
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (t : Tree) (a : Tree.Assignment C t) :
    Tree.Global allow rel t a ↔ Tree.Local allow rel t a := by
  exact HardRecon.Tree.global_iff_local (allow := allow) (rel := rel) htrans t a

theorem nonbinary_not_duplication
    (s : SpeciesTree) {stem : Bool} {n : ℕ} (f : Fin (n + 2) → Tree)
    (hn : n ≠ 0) (c : s.State stem) (h : Tree.allowed s (.node n f) c) :
    c.val.edge = false := by
  exact HardRecon.Tree.nonbinary_not_duplication s f hn c h

theorem daughter_witness_unique
    (s : SpeciesTree) (p : Path) {n : ℕ} (f : Fin (n + 2) → Tree)
    (b c : Fin (n + 2) → Path)
    (hb : ∀ i, b i ∈ s.children p ∧ Tree.commonAncestor (b i) (f i))
    (hc : ∀ i, c i ∈ s.children p ∧ Tree.commonAncestor (c i) (f i)) : b = c := by
  exact HardRecon.Tree.daughter_witness_unique s p f b c hb hc

theorem child_image_in_daughter
    (s : SpeciesTree) {stem : Bool} {n : ℕ} (f : Fin (n + 2) → Tree)
    (c : s.State stem) (a : (i : Fin (n + 2)) → Tree.Assignment (s.State stem) (f i))
    (h : Tree.Local (Tree.allowed s) (fun c d => compatible c.val d.val) (.node n f) (c, a))
    (he : c.val.edge = false) (b : Fin (n + 2) → Path)
    (hb : ∀ i, b i ∈ s.children c.val.path ∧ Tree.commonAncestor (b i) (f i)) :
    ∀ i, b i <+: (Tree.root (f i) (a i)).val.path := by
  exact HardRecon.Tree.child_image_in_daughter s f c a h he b hb

theorem missing_daughters
    {I B : Type*} [Fintype I] [DecidableEq B] (U : Finset B) (b : I → B)
    (hinj : Function.Injective b) (hb : ∀ i, b i ∈ U) :
    (U \ Finset.univ.image b).card = U.card - Fintype.card I ∧ Fintype.card I ≤ U.card := by
  exact HardRecon.missing_daughters U b hinj hb

theorem edgeLoss_first_daughter
    (s : SpeciesTree) {p w : Path} (d : Cell)
    (hp : p ∈ s.vertices) (hw : w ∈ s.children p) (hwd : w <+: d.path) :
    s.edgeLoss ⟨p, true⟩ d = (s.children p).card - 1 + s.edgeLoss ⟨w, true⟩ d := by
  exact HardRecon.edgeLoss_first_daughter s d hp hw hwd

theorem child_decomposition
    {C : Type*} [Fintype C] (allow : Tree → C → Prop) (rel : C → C → Prop)
    {n : ℕ} (f : Fin (n + 2) → Tree) (c : C) (hc : allow (.node n f) c) :
    Nonempty (
      {a : Tree.Assignment C (.node n f) // Tree.Local allow rel (.node n f) a ∧
        Tree.root (.node n f) a = c}
      ≃ ((i : Fin (n + 2)) → {a : Tree.Assignment C (f i) //
        rel c (Tree.root (f i) a) ∧ Tree.Local allow rel (f i) a})) := by
  exact HardRecon.Tree.child_decomposition allow rel f c hc

theorem dp_eq_specification
    {C R : Type*} [Fintype C] [CommSemiring R]
    (allow : Tree → C → Prop) (rel : C → C → Prop)
    (htrans : ∀ {a b c : C}, rel a b → rel b c → rel a c)
    (v : Tree → C → R) (e : C → C → R) (t : Tree) (c : C) :
    Tree.dp allow rel v e t c = Tree.specification allow rel v e t c := by
  exact HardRecon.Tree.dp_eq_specification allow rel htrans v e t c

theorem joint_coefficient
    (s : SpeciesTree) (stem : Bool) (t : Tree) (c : s.State stem) (d l : ℕ) :
    ((Tree.jointProfile s stem t c).coeff d).coeff l = Tree.numberAtCost s stem t c d l := by
  exact HardRecon.Tree.joint_coefficient s stem t c d l

theorem hard_min_max_closed
    (s : SpeciesTree) {stem : Bool} (t : Tree) (a b : Tree.Assignment (s.State stem) t)
    (ha : Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t a)
    (hb : Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t b) :
    Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t
      (Tree.merge (chooseMin (fun c => c.val.rank)) t a b) ∧
    Tree.Global (Tree.allowed s) (fun c d => compatible c.val d.val) t
      (Tree.merge (chooseMax (fun c => c.val.rank)) t a b) := by
  exact HardRecon.Tree.hard_min_max_closed s t a b ha hb

theorem median_consensus
    {V : Type*} [Fintype V] (allow : V → ℕ → Prop) (edge : V → V → Prop)
    {a b c : V → ℕ} (ha : RankFeasible allow edge a) (hb : RankFeasible allow edge b)
    (hc : RankFeasible allow edge c) :
    RankFeasible allow edge (fun v => median (a v) (b v) (c v)) ∧
      ∀ z : V → ℕ,
        totalDistance a (fun v => median (a v) (b v) (c v)) +
        totalDistance b (fun v => median (a v) (b v) (c v)) +
        totalDistance c (fun v => median (a v) (b v) (c v)) ≤
        totalDistance a z + totalDistance b z + totalDistance c z := by
  exact HardRecon.median_consensus allow edge ha hb hc

end HardReconChallenge
