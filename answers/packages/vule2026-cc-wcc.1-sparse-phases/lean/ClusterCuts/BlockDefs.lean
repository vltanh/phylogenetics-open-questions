module

public import ClusterCuts.Defs

@[expose] public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

abbrev Vertex (K m : ℕ) := Fin K × Fin m

def group {K : ℕ} (m : ℕ) (S : Finset (Fin K)) : Finset (Vertex K m) :=
  S ×ˢ univ

def block {K : ℕ} (m : ℕ) (i : Fin K) : Finset (Vertex K m) :=
  group m {i}

def interWeight {K m : ℕ} (w : Vertex K m → Vertex K m → ℝ) (i j : Fin K) : ℝ :=
  ∑ u ∈ block m i, ∑ v ∈ block m j, w u v

def blockChance {K m : ℕ} (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ) (e : Vertex K m × Vertex K m) : ℝ :=
  if e.1.1 = e.2.1 then a e.1.1 * Real.log (m : ℝ) / m
  else b e.1.1 e.2.1 * Real.log (m : ℝ) / (m : ℝ)^2

def allEdges (K m : ℕ) := edgeUniverse (blockLex (K := K) (m := m))

end ClusterCuts
