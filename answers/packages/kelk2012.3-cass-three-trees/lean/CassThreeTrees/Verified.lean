module

public import CassThreeTrees.Defs

@[expose] public section
namespace CassThreeTrees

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

theorem connected_input :
    (List.range wanted.length).foldl (fun seen _ => nearby seen) [3] = wanted ∧
    wanted.foldl Nat.lor 0 = taxa := by
  decide +kernel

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

theorem leaf_deletion_triple :
    ∀ x : Fin 8, let family := restrict wanted (taxa - 2 ^ x.val)
      let (a, b, c) := deletionTriple x
      a ∈ family ∧ b ∈ family ∧ c ∈ family ∧
      compatible a b = false ∧ compatible a c = false ∧ compatible b c = false := by
  decide +kernel

theorem representing_level_three_witness :
    networkChecks figureNetwork = true ∧ covers figureNetwork wanted = true ∧
    internalDeletionChecks figureNetwork = true ∧ reticulationNumber figureNetwork = 3 := by
  decide +kernel

theorem representing_level_four_witness :
    networkChecks properTraceNetwork = true ∧ covers properTraceNetwork wanted = true ∧
    internalDeletionChecks properTraceNetwork = true ∧ reticulationNumber properTraceNetwork = 4 := by
  decide +kernel

end CassThreeTrees
