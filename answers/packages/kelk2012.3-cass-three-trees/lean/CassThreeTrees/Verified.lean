module

public import Mathlib

@[expose] public section

namespace CassThreeTrees

/-- A cluster mask marks its taxa in the low eight bits. -/
abbrev Cluster := Nat

def atoms : List Cluster := [1, 2, 4, 8, 16, 32, 64, 128]

def taxa : Cluster := 255

def firstTree : List Cluster := [3, 15, 12, 240, 144, 96]

def secondTree : List Cluster := [31, 5, 13, 29, 96, 224]

def thirdTree : List Cluster := [113, 241, 14, 12, 48, 112]

def wanted : List Cluster := (firstTree ++ secondTree ++ thirdTree).eraseDups

def compatible (a b : Cluster) : Bool :=
  let shared := a &&& b
  shared == 0 || shared == a || shared == b

def laminar (clusters : List Cluster) : Bool :=
  clusters.all fun a => clusters.all (compatible a)

def restrict (clusters : List Cluster) (ground : Cluster) : List Cluster :=
  ((clusters.map fun c => c &&& ground).filter (· != 0)).eraseDups

theorem three_binary_inputs :
    firstTree.length = 6 ∧ secondTree.length = 6 ∧ thirdTree.length = 6 ∧
    firstTree.Nodup ∧ secondTree.Nodup ∧ thirdTree.Nodup ∧
    firstTree ≠ secondTree ∧ secondTree ≠ thirdTree ∧ firstTree ≠ thirdTree ∧
    laminar (taxa :: atoms ++ firstTree) = true ∧
    laminar (taxa :: atoms ++ secondTree) = true ∧
    laminar (taxa :: atoms ++ thirdTree) = true ∧
    wanted.length = 16 := by
  decide +kernel

theorem separating_input (a : Fin 256) (nontrivial : a.val ∉ 0 :: taxa :: atoms) :
    ∃ b ∈ wanted, compatible a.val b = false := by
  have checked : ((List.range 256).all fun c =>
      (0 :: taxa :: atoms).contains c || wanted.any (fun b => !compatible c b)) = true := by
    decide +kernel
  have row := (List.all_eq_true.mp checked) a.val (List.mem_range.mpr a.isLt)
  have row' : (wanted.any fun b => !compatible a.val b) = true := by
    simpa [List.contains_iff_mem, nontrivial] using row
  simpa using List.any_eq_true.mp row'

def nearby (haveSeen : List Cluster) : List Cluster :=
  wanted.filter fun b => haveSeen.contains b || haveSeen.any (fun a => !compatible a b)

theorem connected_input :
    (List.range wanted.length).foldl (fun seen _ => nearby seen) [3] = wanted ∧
    wanted.foldl Nat.lor 0 = taxa := by
  decide +kernel

def incompatibilityStep (a b : Cluster) : Prop :=
  a ∈ wanted ∧ b ∈ wanted ∧ compatible a b = false

private theorem nearby_preserves_paths {seen : List Cluster}
    (fromRoot : ∀ c ∈ seen, Relation.ReflTransGen incompatibilityStep 3 c)
    (input : ∀ c ∈ seen, c ∈ wanted) {b : Cluster} (member : b ∈ nearby seen) :
    Relation.ReflTransGen incompatibilityStep 3 b := by
  obtain ⟨inWanted, visited⟩ := List.mem_filter.mp member
  by_cases already : b ∈ seen
  · exact fromRoot b already
  · have neighbor : (seen.any fun a => !compatible a b) = true := by
      simpa [List.contains_iff_mem, already] using visited
    obtain ⟨a, inSeen, h⟩ := List.any_eq_true.mp neighbor
    exact (fromRoot a inSeen).tail ⟨input a inSeen, inWanted, by simpa using h⟩

private theorem closure_reaches (rounds seen : List Nat)
    (paths : ∀ c ∈ seen, Relation.ReflTransGen incompatibilityStep 3 c)
    (input : ∀ c ∈ seen, c ∈ wanted) :
    ∀ c ∈ rounds.foldl (fun row _ => nearby row) seen,
      Relation.ReflTransGen incompatibilityStep 3 c := by
  induction rounds generalizing seen with
  | nil => exact paths
  | cons _ tail ih =>
    apply ih (nearby seen)
    · intro c hc
      exact nearby_preserves_paths paths input hc
    · intro c hc
      exact (List.mem_filter.mp hc).1

theorem incompatibility_paths (c : Cluster) (hc : c ∈ wanted) :
    Relation.ReflTransGen incompatibilityStep 3 c := by
  have cert : c ∈ (List.range wanted.length).foldl (fun seen _ => nearby seen) [3] := by
    rw [connected_input.1]
    exact hc
  apply closure_reaches (List.range wanted.length) [3] ?_ ?_ c cert
  · intro a ha
    have eq : a = 3 := List.mem_singleton.mp ha
    subst a
    exact .refl
  · intro a ha
    have eq : a = 3 := List.mem_singleton.mp ha
    subst a
    decide

def deletionTriple (x : Fin 8) : Cluster × Cluster × Cluster :=
  match x.val with
  | 0 => (28, 48, 144)
  | 1 => (29, 48, 144)
  | 2 => (3, 9, 10)
  | 3 => (3, 5, 6)
  | _ => (3, 5, 14)

theorem leaf_deletion_triple :
    ∀ x : Fin 8, let family := restrict wanted (taxa - 2 ^ x.val)
      let (a, b, c) := deletionTriple x
      a ∈ family ∧ b ∈ family ∧ c ∈ family ∧
      compatible a b = false ∧ compatible a c = false ∧ compatible b c = false := by
  decide +kernel

structure Network where
  children : Array (List Nat)
  labels : Array Cluster

def parents (G : Network) (v : Nat) : List Nat :=
  (List.range G.children.size).filter fun u => G.children[u]!.contains v

def networkChecks (G : Network) : Bool :=
  let N := G.children.size
  let degrees := (List.range N).all fun v =>
    let children := G.children[v]!
    let incoming := (parents G v).length
    children.all (fun w => v < w && w < N) &&
    children.eraseDups == children &&
    (if v = 0 then incoming == 0 && children.length == 2
     else if G.labels[v]! == 0 then
       (incoming == 1 && children.length == 2) || (incoming ≥ 2 && children.length == 1)
     else incoming == 1 && children.isEmpty)
  let leaves := G.labels.toList.filter (· != 0)
  N == G.labels.size && degrees && leaves.length == atoms.length && atoms.all leaves.contains

/-- A switching records the kept parent of each reticulation. -/
def switchings (G : Network) : List (List (Nat × Nat)) :=
  (List.range G.children.size).foldr (fun v choices =>
    let incoming := parents G v
    if incoming.length ≤ 1 then choices else
      incoming.flatMap fun u => choices.map fun sw => (v, u) :: sw) [[]]

def clusterRows (G : Network) (choice : List (Nat × Nat)) : List (Nat × Cluster) :=
  (List.range G.children.size).reverse.foldl (fun known u =>
    let cluster := G.children[u]!.foldl (fun fromChildren v =>
      if (choice.lookup v).getD u == u then
        fromChildren ||| (known.lookup v).getD 0
      else fromChildren) G.labels[u]!
    (u, cluster) :: known) []

def covers (G : Network) (clusters : List Cluster) : Bool :=
  let displayed := (switchings G).flatMap fun sw => (clusterRows G sw).tail.map Prod.snd
  clusters.all displayed.contains

def reticulationNumber (G : Network) : Nat :=
  (List.range G.children.size).foldl (fun total v => total + ((parents G v).length - 1)) 0

def neighbors (G : Network) (v : Nat) : List Nat :=
  G.children[v]! ++ parents G v

def internalVertices (G : Network) : List Nat :=
  (List.range G.children.size).filter fun v => G.labels[v]! == 0

def growConnected (G : Network) (alive seen : List Nat) : List Nat :=
  alive.filter fun v => seen.contains v || (neighbors G v).any seen.contains

def internalDeletionChecks (G : Network) : Bool :=
  let core := internalVertices G
  let rounds := List.range core.length
  core.all fun cut =>
    let alive := core.erase cut
    match alive with
    | [] => false
    | start :: _ => rounds.foldl (fun seen _ => growConnected G alive seen) [start] == alive

def figureNetwork : Network := {
  children := #[
    [1, 2], [3, 4], [5, 6], [7, 17], [8, 9], [10, 18], [11, 12], [], [],
    [13, 15], [], [], [14, 15], [], [], [16], [17, 18], [19], [20], [], []
  ]
  labels := #[0, 0, 0, 0, 0, 0, 0, 128, 64, 0, 2, 8, 0, 32, 4, 0, 0, 0, 0, 16, 1]
}

def properTraceNetwork : Network := {
  children := #[
    [1, 2], [3, 15], [4, 16], [5, 6], [7, 8], [9, 14], [10, 11], [12, 13],
    [14, 15], [], [], [16, 18], [], [17, 18], [19], [20], [21], [], [22], [], [], [], []
  ]
  labels := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 64, 0, 8, 0, 0, 0, 0, 4, 0, 16, 128, 2, 1]
}

theorem representing_level_three_witness :
    networkChecks figureNetwork = true ∧ covers figureNetwork wanted = true ∧
    internalDeletionChecks figureNetwork = true ∧ reticulationNumber figureNetwork = 3 := by
  decide +kernel

theorem representing_level_four_witness :
    networkChecks properTraceNetwork = true ∧ covers properTraceNetwork wanted = true ∧
    internalDeletionChecks properTraceNetwork = true ∧ reticulationNumber properTraceNetwork = 4 := by
  decide +kernel

end CassThreeTrees
