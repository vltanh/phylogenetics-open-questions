module

public import PhylogeneticNumber.Model

@[expose] public section

namespace PhylogeneticNumber

open Finset
open scoped BigOperators

private theorem memChanging {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A) (e : Fin n) :
    e ∈ changing T value ↔ value (T.parent e) ≠ value e.succ := by
  classical
  simp [changing]

/-- Summing the rooted component counts counts each change once and includes the root. -/
theorem componentSum {n r : ℕ} (T : Tree n) (value : Vertex n → Fin r) :
    (∑ s, componentCount T value s) = (changing T value).card + 1 := by
  classical
  let entered (e : Fin n) (s : Fin r) := value e.succ = s ∧ value (T.parent e) ≠ s
  have root : (∑ s : Fin r, if value 0 = s then 1 else 0) = 1 := by simp
  have edges (e : Fin n) : (∑ s, if entered e s then 1 else 0) =
      (if value (T.parent e) ≠ value e.succ then 1 else 0) := by
    by_cases h : value (T.parent e) = value e.succ
    · simp [entered,h]
    · have gate (s : Fin r) : entered e s ↔ value e.succ = s := by
        constructor
        · exact And.left
        · intro hs
          exact ⟨hs, by simpa [← hs] using h⟩
      simp [h,gate]
  unfold componentCount
  rw [sum_add_distrib, root]
  have counts (s : Fin r) :
      (univ.filter fun e : Fin n => entered e s).card = ∑ e, if entered e s then (1 : ℕ) else 0 := by
    simp
  change 1 + (∑ s, (univ.filter fun e : Fin n => entered e s).card) = _
  simp_rw [counts]
  rw [sum_comm]
  simp_rw [edges]
  rw [sum_boole]
  simp [changing, add_comm]

/-- A binary projection has Hamming length at most the aggregate coordinate budget. -/
theorem binaryLengthBound {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (ℓ : ℕ) (positive : 1 ≤ ℓ) (cap : binaryCap T code ℓ) :
    (∑ e, hamming (code (T.parent e)) (code e.succ)) ≤ k * (2 * ℓ - 1) := by
  classical
  have coordinate (i : Fin k) : (changing T (fun v => code v i)).card ≤ 2 * ℓ - 1 := by
    have bound : (∑ s, componentCount T (fun v => code v i) s) ≤ ∑ _ : Fin 2, ℓ :=
      sum_le_sum fun s _ => cap i s
    rw [componentSum] at bound
    simp at bound
    omega
  have length_eq : (∑ e, hamming (code (T.parent e)) (code e.succ)) =
      ∑ i, (changing T (fun v => code v i)).card := by
    let cost (e : Fin n) (i : Fin k) : ℕ := if code (T.parent e) i ≠ code e.succ i then 1 else 0
    have row (e : Fin n) : hamming (code (T.parent e)) (code e.succ) = ∑ i, cost e i := by
      unfold hamming cost
      rw [sum_boole]
      exact congrArg Finset.card (by ext i; simp)
    have col (i : Fin k) : (changing T (fun v => code v i)).card = ∑ e, cost e i := by
      unfold changing cost
      rw [sum_boole]
      exact congrArg Finset.card (by ext i; simp)
    simp_rw [row,col]
    exact sum_comm
  rw [length_eq]
  calc
    _ ≤ ∑ _ : Fin k, (2 * ℓ - 1) := sum_le_sum fun i _ => coordinate i
    _ = _ := by simp

private noncomputable def entries {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A) :
    Finset (Vertex n) := insert 0 ((changing T value).map ⟨Fin.succ, Fin.succ_injective n⟩)

private theorem entryCard {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A) :
    (entries T value).card = (changing T value).card + 1 := by
  unfold entries
  rw [card_insert_of_notMem, card_map]
  simp [Fin.succ_ne_zero]

private abbrev sameEdge {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A) (c : A) :=
  fun x y => adjacent T x y ∧ value x = c ∧ value y = c

private theorem sameEdgeSymm {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A) (c : A) :
    Std.Symm (sameEdge T value c) := by
  constructor
  rintro x y ⟨⟨e, he⟩, hx,hy⟩
  exact ⟨⟨e, he.symm⟩, hy,hx⟩

private theorem reachesEntry {n : ℕ} {A : Type*} (T : Tree n) (value : Vertex n → A) (v : Vertex n) :
    ∃ w ∈ entries T value, value w = value v ∧
      Relation.ReflTransGen (sameEdge T value (value v)) w v := by
  classical
  induction v using (measure (fun x : Vertex n => x.val)).wf.induction with
  | h v ih =>
    refine Fin.cases ?_ (fun e => ?_) v ih
    · intro _
      exact ⟨0, mem_insert_self _ _, rfl, Relation.ReflTransGen.refl⟩
    · intro prior
      by_cases changed : value (T.parent e) ≠ value e.succ
      · refine ⟨e.succ, mem_insert_of_mem ?_, rfl, Relation.ReflTransGen.refl⟩
        apply mem_map.mpr
        exact ⟨e, by simp [changing,changed], rfl⟩
      · have eq : value (T.parent e) = value e.succ := not_ne_iff.mp changed
        obtain ⟨w, hw, same, walks⟩ := prior (T.parent e) (T.increasing e)
        refine ⟨w, hw, same.trans eq, ?_⟩
        have path : Relation.ReflTransGen (sameEdge T value (value e.succ)) w (T.parent e) := by
          rw [← eq]
          exact walks
        exact path.tail ⟨⟨e, Or.inl ⟨rfl,rfl⟩⟩, eq,rfl⟩

private theorem hammingPos {k : ℕ} {a b : Code k} (ne : a ≠ b) : 0 < hamming a b := by
  unfold hamming
  have witness : ∃ i, a i ≠ b i := by
    by_contra! same
    exact ne (funext same)
  obtain ⟨i, diff⟩ := witness
  exact card_pos.mpr ⟨i, by simp [diff]⟩

/-- Saturation forces connected observed fibers and unit-length nonconstant edges. -/
theorem saturatedProjection {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P : Finset (Code k)) (ℓ : ℕ) (positive : 1 ≤ ℓ)
    (size : P.card = k * (2 * ℓ - 1) + 1)
    (present : ∀ p ∈ P, ∃ v, code v = p)
    (cap : binaryCap T code ℓ) : saturated T code P := by
  classical
  let E := changing T code
  let R := entries T code
  have onto : P ⊆ R.image code := by
    intro p hp
    obtain ⟨v, hv⟩ := present p hp
    obtain ⟨w, hw, heq, _⟩ := reachesEntry T code v
    exact mem_image.mpr ⟨w, hw, heq.trans hv⟩
  have entry_card : R.card = E.card + 1 := entryCard T code
  let indicator (e : Fin n) : ℕ := if e ∈ E then 1 else 0
  have indict : (∑ e, indicator e) = E.card := by simp [indicator]
  have edge_le (e : Fin n) : indicator e ≤ hamming (code (T.parent e)) (code e.succ) := by
    by_cases he : code (T.parent e) = code e.succ
    · simp [indicator,E,changing,he]
    · have pos := hammingPos he
      simpa [indicator,E,changing,he] using Nat.succ_le_of_lt pos
  have budget := binaryLengthBound T code ℓ positive cap
  have lower₁ := card_le_card onto
  have lower₂ : (R.image code).card ≤ R.card := card_image_le
  have lower₃ : E.card ≤ ∑ e, hamming (code (T.parent e)) (code e.succ) := by
    rw [← indict]
    exact sum_le_sum fun e _ => edge_le e
  have cards : (R.image code).card = R.card := by omega
  have exact_image : P = R.image code := eq_of_subset_of_card_le onto (by omega)
  have inject : Set.InjOn code R := card_image_iff.mp cards
  constructor
  · intro x
    obtain ⟨w, hw, heq, _⟩ := reachesEntry T code x
    rw [exact_image]
    exact mem_image.mpr ⟨w,hw,heq⟩
  constructor
  · intro x y same
    obtain ⟨u, hu, hux, px⟩ := reachesEntry T code x
    obtain ⟨v, hv, hvy, py⟩ := reachesEntry T code y
    have equal : u = v := inject hu hv (hux.trans (same.trans hvy.symm))
    subst v
    rw [← same] at py
    let := sameEdgeSymm T code (code x)
    let := Relation.ReflTransGen.stdSymm (r := sameEdge T code (code x))
    exact ⟨rfl, same.symm, (symm px).trans py⟩
  · intro e
    by_contra! long
    have strict : (∑ i, indicator i) < ∑ i, hamming (code (T.parent i)) (code i.succ) := by
      apply sum_lt_sum (fun i _ => edge_le i)
      refine ⟨e, mem_univ _, ?_⟩
      have iLe : indicator e ≤ 1 := by unfold indicator; split <;> omega
      omega
    rw [indict] at strict
    omega

private theorem coloredEntryCard {n : ℕ} {A : Type*} [DecidableEq A] (T : Tree n)
    (value : Vertex n → A) (s : A) :
    ((entries T value).filter (fun v => value v = s)).card = componentCount T value s := by
  classical
  let emb : Fin n ↪ Vertex n := ⟨Fin.succ, Fin.succ_injective n⟩
  let into := univ.filter fun e : Fin n => value e.succ = s ∧ value (T.parent e) ≠ s
  have select : ((changing T value).map emb).filter (fun v => value v = s) = into.map emb := by
    ext v
    constructor
    · intro hv
      obtain ⟨hm, hs⟩ := mem_filter.mp hv
      obtain ⟨e, he, hv⟩ := mem_map.mp hm
      refine mem_map.mpr ⟨e, ?_, hv⟩
      have diff : value (T.parent e) ≠ value e.succ := (memChanging T value e).mp he
      have eq : value e.succ = s := by simpa [← hv,emb] using hs
      exact mem_filter.mpr ⟨mem_univ _, eq, by simpa [eq] using diff⟩
    · intro hv
      obtain ⟨e, he, hv⟩ := mem_map.mp hv
      obtain ⟨_, hs, diff⟩ := mem_filter.mp he
      have change : value (T.parent e) ≠ value e.succ := by simpa [hs] using diff
      exact mem_filter.mpr ⟨mem_map.mpr ⟨e, (memChanging T value e).mpr change, hv⟩,
        by simpa [← hv,emb] using hs⟩
  have root_not : (0 : Vertex n) ∉ into.map emb := by simp [emb, Fin.succ_ne_zero]
  change ((insert 0 ((changing T value).map emb)).filter (fun v => value v = s)).card = _
  rw [filter_insert, select]
  unfold componentCount
  by_cases hs : value 0 = s
  · rw [ite_eq_left hs, ite_eq_left hs, card_insert_of_notMem root_not, card_map]
    exact Nat.add_comm _ _
  · simp [hs,into]

/-- Pairwise disconnected witnesses of one state are bounded by its component count. -/
theorem distinctWitnessesBound {n : ℕ} {A I : Type*} [DecidableEq A] [Fintype I]
    (T : Tree n) (value : Vertex n → A) (s : A) (witness : I → Vertex n)
    (same : ∀ i, value (witness i) = s)
    (separate : ∀ i j, i ≠ j → ¬ connectedWithin T value s (witness i) (witness j)) :
    Fintype.card I ≤ componentCount T value s := by
  classical
  have representatives (i : I) : ∃ v ∈ (entries T value).filter (fun x => value x = s),
      Relation.ReflTransGen (sameEdge T value s) v (witness i) := by
    obtain ⟨v, hv, color, path⟩ := reachesEntry T value (witness i)
    rw [same i] at color path
    exact ⟨v, mem_filter.mpr ⟨hv,color⟩, path⟩
  choose representative mem path using representatives
  have inject : Function.Injective representative := by
    intro i j eq
    by_contra ne
    apply separate i j ne
    have first := path i
    rw [eq] at first
    let := sameEdgeSymm T value s
    let := Relation.ReflTransGen.stdSymm (r := sameEdge T value s)
    exact ⟨same i, same j, (symm first).trans (path j)⟩
  have bound : (univ.image representative).card ≤
      ((entries T value).filter (fun x => value x = s)).card := by
    apply card_le_card
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem i
  rw [card_image_of_injOn inject.injOn, card_univ, coloredEntryCard] at bound
  exact bound

/-- A long marked-fiber path would supply more state-two components than the budget permits. -/
theorem markerWitnessObstruction {n k : ℕ} (T : Tree n) (value : Vertex n → Fin 3)
    (visited marked : Finset (Code k)) (ℓ : ℕ)
    (long : 2 * ℓ + 1 ≤ visited.card) (markCap : marked.card ≤ ℓ)
    (witness : ↥(visited \ marked) → Vertex n)
    (stateTwo : ∀ i, value (witness i) = 2)
    (separate : ∀ i j, i ≠ j → ¬ connectedWithin T value 2 (witness i) (witness j)) :
    ℓ < componentCount T value 2 := by
  have count := distinctWitnessesBound T value 2 witness stateTwo separate
  rw [Fintype.card_coe] at count
  have rest : visited.card ≤ (visited \ marked).card + marked.card := by
    have union_cover : visited ⊆ (visited \ marked) ∪ marked := by
      intro x hx
      by_cases hm : x ∈ marked
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
    exact (card_le_card union_cover).trans (card_union_le _ _)
  omega

end PhylogeneticNumber
