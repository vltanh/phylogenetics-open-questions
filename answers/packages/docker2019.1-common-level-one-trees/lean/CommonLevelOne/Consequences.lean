module

public import CommonLevelOne.Clusters
public import CommonLevelOne.Components

@[expose] public section

namespace CommonLevelOne

variable {α V I : Type} [DecidableEq α]

theorem joint_iff_balanced (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i)) :
    (∃ σ, CommonTree N₀ N σ) ↔ Balanced (clusterEdges N₀ N L₀ L) := by
  rw [← feasible_iff_balanced]
  exact exists_congr fun σ => common_clusters N₀ N v₀ v L₀ L h₀ h σ

theorem distinct_common_count [Finite V]
    (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (σ : V → Bool) (hs : CommonTree N₀ N σ) :
    Nat.card {b : Finset α → Prop //
      ∃ τ, CommonTree N₀ N τ ∧ (fun C => N₀.appears C τ) = b} =
        2 ^ Nat.card (FreeVisible (clusterEdges N₀ N L₀ L) (Observed L₀)) := by
  have he : CommonTree N₀ N = Feasible (clusterEdges N₀ N L₀ L) :=
    funext fun τ => propext (common_clusters N₀ N v₀ v L₀ L h₀ h τ)
  rw [he] at hs ⊢
  refine readout_count _ _ (fun τ C => N₀.appears C τ) σ hs ?_
  intro x y
  rw [← Network.same_clades N₀ v₀ L₀ h₀,
    Tree.iso_clades (Network.realized_valid _ v₀ x).2 (Network.realized_valid _ v₀ y).2]
  exact ⟨fun eq C => Iff.of_eq (congrFun eq C), fun cl => funext fun C => propext (cl C)⟩

theorem least_cost (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (σ : V → Bool) (hs : CommonTree N₀ N σ)
    (cost : V → Bool → ℚ) (S : Finset V) :
    let E := clusterEdges N₀ N L₀ L
    let out := flipBy E σ (cheapest E σ cost S)
    CommonTree N₀ N out ∧
      ∀ τ, CommonTree N₀ N τ → (∑ v ∈ S, cost v (out v)) ≤ ∑ v ∈ S, cost v (τ v) := by
  have he : CommonTree N₀ N = Feasible (clusterEdges N₀ N L₀ L) :=
    funext fun τ => propext (common_clusters N₀ N v₀ v L₀ L h₀ h τ)
  rw [he] at hs ⊢
  exact minimum_cost _ σ hs cost S

end CommonLevelOne
