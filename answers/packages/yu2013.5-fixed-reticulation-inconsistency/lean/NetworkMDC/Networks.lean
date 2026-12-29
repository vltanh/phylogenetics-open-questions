import Mathlib

/-! Literal finite directed graphs and exhaustive coalescent-history scores.
No displayed-tree suppression and no asserted score oracle are used. -/
namespace NetworkMDC

abbrev Vertex := Fin 9
abbrev Edge := Vertex × Vertex
abbrev GeneVertex := Fin 7
abbrev GeneEdge := GeneVertex × GeneVertex

/-- Taxa are vertices 0,1,2,3; the root is 6 in both networks. -/
def trueNetwork : List Edge :=
  [(4,3),(4,8),(5,4),(5,7),(6,0),(6,5),(7,1),(7,8),(8,2)]
def rivalNetwork : List Edge :=
  [(4,2),(4,8),(5,1),(5,4),(6,5),(6,7),(7,0),(7,8),(8,3)]

/-- Postorder labels 4,5,6 encode the three gene coalescences. -/
def geneEdges : Fin 15 → List GeneEdge := ![
  [(4,2),(4,3),(5,1),(5,4),(6,0),(6,5)],
  [(4,1),(4,2),(5,3),(5,4),(6,0),(6,5)],
  [(4,1),(4,3),(5,2),(5,4),(6,0),(6,5)],
  [(4,0),(4,1),(5,2),(5,3),(6,4),(6,5)],
  [(4,0),(4,2),(5,1),(5,3),(6,4),(6,5)],
  [(4,0),(4,3),(5,1),(5,2),(6,4),(6,5)],
  [(4,1),(4,2),(5,0),(5,4),(6,3),(6,5)],
  [(4,0),(4,1),(5,2),(5,4),(6,3),(6,5)],
  [(4,0),(4,2),(5,1),(5,4),(6,3),(6,5)],
  [(4,1),(4,3),(5,0),(5,4),(6,2),(6,5)],
  [(4,0),(4,1),(5,3),(5,4),(6,2),(6,5)],
  [(4,0),(4,3),(5,1),(5,4),(6,2),(6,5)],
  [(4,2),(4,3),(5,0),(5,4),(6,1),(6,5)],
  [(4,0),(4,2),(5,3),(5,4),(6,1),(6,5)],
  [(4,0),(4,3),(5,2),(5,4),(6,1),(6,5)]]

/-- All paths of at most `fuel` arcs, including a zero-length path. -/
def paths (E : List Edge) : ℕ → Vertex → Vertex → List (List Edge)
  | 0, u, v => if u = v then [[]] else []
  | fuel + 1, u, v =>
      (if u = v then [[]] else []) ++
      E.flatMap (fun e => if e.1 = u then
        (paths E fuel e.2 v).map (fun p => e :: p) else [])

/-- The usual endpoint-compatible directed walk predicate. -/
def IsWalk (E : List Edge) : Vertex → Vertex → List Edge → Prop
  | u, v, [] => u = v
  | u, v, e :: p => e.1 = u ∧ e ∈ E ∧ IsWalk E e.2 v p

/-- Every directed walk is present, and every enumerated object is a walk. -/
theorem paths_iff (E : List Edge) (fuel : ℕ) (u v : Vertex) (p : List Edge) :
    p ∈ paths E fuel u v ↔ IsWalk E u v p ∧ p.length ≤ fuel := by
  induction fuel generalizing u v p with
  | zero => cases p <;> by_cases h : u = v <;> simp [paths, IsWalk, h]
  | succ fuel ih =>
    cases p with
    | nil => by_cases h : u = v <;> simp [paths, IsWalk, h]
    | cons e p =>
      simp only [paths, List.mem_append, List.mem_flatMap]
      simp [List.mem_map, IsWalk, ih, and_assoc, and_left_comm, and_comm]
      constructor
      · rintro ⟨w, hw, hlen, he, hmem⟩
        subst e
        exact ⟨hw, rfl, hlen, hmem⟩
      · rintro ⟨hp, hu, hlen, hmem⟩
        have he : (u, e.2) = e := Prod.ext hu.symm rfl
        exact ⟨e.2, hp, hlen, he, he.symm ▸ hmem⟩

/-- Strict topological ranks bound every directed path length. -/
theorem walk_rank_bound (E : List Edge) (rank : Vertex → ℕ)
    (h : ∀ e ∈ E, rank e.2 < rank e.1) (u v : Vertex) (p : List Edge)
    (hp : IsWalk E u v p) : p.length + rank v ≤ rank u := by
  induction p generalizing u with
  | nil =>
    have huv : u = v := hp
    subst v
    simp
  | cons e p ih =>
    obtain ⟨he, hmem, htail⟩ := hp
    have hstep := h e hmem
    have hind := ih e.2 htail
    simp only [List.length_cons]
    subst u
    omega

def trueRank : Vertex → ℕ := ![0,1,2,3,5,7,8,6,4]
def rivalRank : Vertex → ℕ := ![0,1,2,3,5,6,8,7,4]

theorem network_ranks :
    (∀ e ∈ trueNetwork, trueRank e.2 < trueRank e.1) ∧
    (∀ e ∈ rivalNetwork, rivalRank e.2 < rivalRank e.1) ∧
    (∀ v, trueRank v ≤ 8) ∧ (∀ v, rivalRank v ≤ 8) := by decide

theorem true_paths_complete (u v : Vertex) (p : List Edge) :
    p ∈ paths trueNetwork 9 u v ↔ IsWalk trueNetwork u v p := by
  rw [paths_iff]
  constructor
  · exact And.left
  · intro hp
    have h := walk_rank_bound trueNetwork trueRank network_ranks.1 u v p hp
    have hmax := network_ranks.2.2.1 u
    exact ⟨hp, by omega⟩

theorem rival_paths_complete (u v : Vertex) (p : List Edge) :
    p ∈ paths rivalNetwork 9 u v ↔ IsWalk rivalNetwork u v p := by
  rw [paths_iff]
  constructor
  · exact And.left
  · intro hp
    have h := walk_rank_bound rivalNetwork rivalRank network_ranks.2.1 u v p hp
    have hmax := network_ranks.2.2.2 u
    exact ⟨hp, by omega⟩

/-- All assignments of the three internal gene vertices. -/
def internalMaps : List (Fin 3 → Vertex) :=
  (List.finRange 9).flatMap fun a =>
    (List.finRange 9).flatMap fun b =>
      (List.finRange 9).map fun c => ![a,b,c]

theorem internalMaps_complete (f : Fin 3 → Vertex) : f ∈ internalMaps := by
  have hf : f = ![f 0, f 1, f 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hf]
  simp [internalMaps]

def geneMap (f : Fin 3 → Vertex) (v : GeneVertex) : Vertex :=
  if h : v.val < 4 then ⟨v.val, by omega⟩
  else f ⟨v.val - 4, by omega⟩

/-- A Cartesian product, retaining all selected paths as separate objects. -/
def choices {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | a :: as => a.flatMap fun x => (choices as).map (fun xs => x :: xs)

theorem choices_iff {α : Type*} (as : List (List α)) (xs : List α) :
    xs ∈ choices as ↔ List.Forall₂ (fun x a => x ∈ a) xs as := by
  induction as generalizing xs with
  | nil => cases xs <;> simp [choices]
  | cons a as ih =>
    cases xs with
    | nil => simp [choices]
    | cons x xs => simp [choices, ih, List.forall₂_cons]

def histories (E : List Edge) (i : Fin 15) : List (List (List Edge)) :=
  internalMaps.flatMap fun f =>
    choices ((geneEdges i).map fun e => paths E 9 (geneMap f e.1) (geneMap f e.2))

/-- Each occurrence of an arc in a path is one exiting lineage.
Natural subtraction gives zero for an unused arc. -/
def historyCost (E : List Edge) (H : List (List Edge)) : ℕ :=
  (E.map fun e => H.flatten.count e - 1).sum

/-- Exact finite minimum; 54 exceeds every score used below and is the empty-set sentinel. -/
def mdc (E : List Edge) (i : Fin 15) : ℕ :=
  ((histories E i).map (historyCost E)).foldr min 54

/-- Intrinsic history semantics: arbitrary internal map and one path per gene edge. -/
def IsHistory (E : List Edge) (i : Fin 15) (H : List (List Edge)) : Prop :=
  ∃ f : Fin 3 → Vertex,
    List.Forall₂ (fun p e => IsWalk E (geneMap f e.1) (geneMap f e.2) p) H (geneEdges i)

/-- Completeness of the history search on either concrete network. -/
theorem histories_iff (E : List Edge)
    (hE : ∀ u v p, p ∈ paths E 9 u v ↔ IsWalk E u v p)
    (i : Fin 15) (H : List (List Edge)) :
    H ∈ histories E i ↔ IsHistory E i H := by
  simp only [histories, List.mem_flatMap, choices_iff, IsHistory]
  constructor
  · rintro ⟨f, _, hf⟩
    refine ⟨f, ?_⟩
    rw [List.forall₂_map_right_iff] at hf
    exact hf.imp (fun p e hp => (hE _ _ _).mp hp)
  · rintro ⟨f, hf⟩
    refine ⟨f, internalMaps_complete f, ?_⟩
    rw [List.forall₂_map_right_iff]
    exact hf.imp (fun p e hp => (hE _ _ _).mpr hp)

theorem foldr_min_le_member (xs : List ℕ) (cap a : ℕ) (ha : a ∈ xs) :
    xs.foldr min cap ≤ a := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with hab | hab
    · subst a
      exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hab)

theorem foldr_min_attained (xs : List ℕ) (cap : ℕ) :
    xs.foldr min cap = cap ∨ xs.foldr min cap ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    by_cases h : a ≤ as.foldr min cap
    · right
      simp [List.foldr, min_eq_left h]
    · rw [List.foldr, min_eq_right (le_of_not_ge h)]
      rcases ih with hc | hm
      · exact Or.inl hc
      · exact Or.inr (List.mem_cons_of_mem _ hm)

/-- The computed value is an attained minimum of intrinsic graph histories. -/
theorem mdc_is_minimum (E : List Edge)
    (hE : ∀ u v p, p ∈ paths E 9 u v ↔ IsWalk E u v p)
    (i : Fin 15) (hsmall : mdc E i < 54) :
    (∀ H, IsHistory E i H → mdc E i ≤ historyCost E H) ∧
    (∃ H, IsHistory E i H ∧ historyCost E H = mdc E i) := by
  constructor
  · intro H hH
    apply foldr_min_le_member
    exact List.mem_map.mpr ⟨H, (histories_iff E hE i H).mpr hH, rfl⟩
  · have hm := foldr_min_attained ((histories E i).map (historyCost E)) 54
    rcases hm with hc | hm
    · change mdc E i = 54 at hc
      omega
    · obtain ⟨H, hH, hc⟩ := List.mem_map.mp hm
      exact ⟨H, (histories_iff E hE i H).mp hH, hc⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The literal graph computation for all fifteen rooted gene topologies. -/
theorem literal_cost_table :
    List.ofFn (mdc trueNetwork) = [0,0,1,1,2,1,1,3,3,2,3,3,1,3,3] ∧
    List.ofFn (mdc rivalNetwork) = [0,1,1,1,2,0,1,2,2,2,2,1,1,2,1] := by
  have htrue : mdc trueNetwork = ![0,0,1,1,2,1,1,3,3,2,3,3,1,3,3] := by
    funext i
    fin_cases i <;> decide +kernel
  have hrival : mdc rivalNetwork = ![0,1,1,1,2,0,1,2,2,2,2,1,1,2,1] := by
    funext i
    fin_cases i <;> decide +kernel
  rw [htrue, hrival]
  decide

def indegree (E : List Edge) (v : Vertex) : ℕ := (E.filter (fun e => e.2 = v)).length
def outdegree (E : List Edge) (v : Vertex) : ℕ := (E.filter (fun e => e.1 = v)).length

def BinaryNetwork (E : List Edge) : Prop :=
  E.Nodup ∧ indegree E 6 = 0 ∧ outdegree E 6 = 2 ∧
  (∀ v : Vertex, v.val < 4 → indegree E v = 1 ∧ outdegree E v = 0) ∧
  (∀ v : Vertex, 4 ≤ v.val → v ≠ 6 →
    (indegree E v = 1 ∧ outdegree E v = 2) ∨
    (indegree E v = 2 ∧ outdegree E v = 1)) ∧
  (∀ v : Vertex, paths E 9 6 v ≠ [])

def TreeChild (E : List Edge) : Prop :=
  ∀ v : Vertex, 0 < outdegree E v → ∃ w : Vertex, (v,w) ∈ E ∧ indegree E w = 1

def NoShortcut (E : List Edge) : Prop :=
  ∀ e ∈ E, ∀ p ∈ paths E 9 e.1 e.2, p.length ≤ 1

def ReticulationCount (E : List Edge) : ℕ :=
  ((List.finRange 9).filter fun v => indegree E v = 2).length

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem network_properties :
    BinaryNetwork trueNetwork ∧ BinaryNetwork rivalNetwork ∧
    TreeChild trueNetwork ∧ TreeChild rivalNetwork ∧
    NoShortcut trueNetwork ∧ NoShortcut rivalNetwork ∧
    ReticulationCount trueNetwork = 1 ∧ ReticulationCount rivalNetwork = 1 ∧
    (∃ v : Vertex, v.val < 4 ∧ (6,v) ∈ trueNetwork) ∧
    (¬ ∃ v : Vertex, v.val < 4 ∧ (6,v) ∈ rivalNetwork) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BinaryNetwork
    decide +kernel
  · unfold BinaryNetwork
    decide +kernel
  · unfold TreeChild
    decide +kernel
  · unfold TreeChild
    decide +kernel
  · unfold NoShortcut
    decide +kernel
  · unfold NoShortcut
    decide +kernel
  · decide
  · decide
  · decide
  · decide

end NetworkMDC
