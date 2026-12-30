module

public import WeightedPaths.Defs

@[expose] public noncomputable section

namespace WeightedPaths

open scoped Classical BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem simple_path_mem_routes {n : ℕ} {G : Graph n} {i j : Fin n} {w : List ℕ}
    (hn : w.Nodup) (hv : ∀ a ∈ w, a ∈ G.verts)
    (hh : w.head? = some (G.lab i)) (hl : w.getLast? = some (G.lab j))
    (he : ∀ e ∈ w.zip w.tail, adj G e.1 e.2) :
    w ∈ routes G i j := by
  apply Finset.mem_filter.mpr ⟨?_, hh, hl, he⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨w.toFinset, Finset.mem_powerset.mpr (fun a ha => hv a (List.mem_toFinset.mp ha)), ?_⟩
  exact List.mem_toFinset.mpr (List.mem_permutations.mpr (List.toFinset_toList hn).symm)

private theorem route_membership (i j : Fin 3) (paths : List (List ℕ))
    (legal : ∀ w ∈ paths, w.Nodup ∧ (∀ a ∈ w, a ∈ first.graph.verts) ∧
      w.head? = some (first.graph.lab i) ∧ w.getLast? = some (first.graph.lab j) ∧
      ∀ e ∈ w.zip w.tail, adj first.graph e.1 e.2) :
    ∀ w ∈ paths, w ∈ routes first.graph i j := by
  intro w hw
  obtain ⟨hn,hv,hh,hl,he⟩ := legal w hw
  exact @simple_path_mem_routes 3 first.graph i j w hn hv hh hl he

theorem theta_paths_present (v : WeightVector) :
    (∀ w ∈ xyRoutes, w ∈ routes (theta v).graph 0 1) ∧
    (∀ w ∈ xzRoutes, w ∈ routes (theta v).graph 0 2) ∧
    (∀ w ∈ yzRoutes, w ∈ routes (theta v).graph 1 2) := by
  change (∀ w ∈ xyRoutes, w ∈ routes first.graph 0 1) ∧
    (∀ w ∈ xzRoutes, w ∈ routes first.graph 0 2) ∧
    (∀ w ∈ yzRoutes, w ∈ routes first.graph 1 2)
  exact ⟨route_membership 0 1 xyRoutes (by decide +kernel),
    route_membership 0 2 xzRoutes (by decide +kernel),
    route_membership 1 2 yzRoutes (by decide +kernel)⟩

theorem theta_route_lengths (v : WeightVector) :
    (xyRoutes.map (lengthOf (theta v)), xzRoutes.map (lengthOf (theta v)),
      yzRoutes.map (lengthOf (theta v))) = readings v := by
  simp [xyRoutes, xzRoutes, yzRoutes, readings, lengthOf, value, theta, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals ring

end WeightedPaths
