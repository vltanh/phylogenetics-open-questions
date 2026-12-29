module

public import CommonLevelOne.ClusterDefs
public import CommonLevelOne.ComponentDefs
public import CommonLevelOne.Defs
public import CommonLevelOne.FaceDefs
public import CommonLevelOne.GallDefs

@[expose] public section

namespace CommonLevelOneChallenge
open CommonLevelOne

theorem gall_ports {α : Type} (a b : List α) (z : α) (bit : Bool) :
    ∃ t, CommonLevelOne.Tree.gall a b z bit = some t ∧ t.leaves.Perm (a ++ b ++ [z]) := by
  sorry

theorem gall_bind {α β : Type} (a b : List α) (z : α) (bit : Bool) (t : CommonLevelOne.Tree α)
    (ht : CommonLevelOne.Tree.gall a b z bit = some t) (g : α → CommonLevelOne.Tree β) :
    CommonLevelOne.Tree.switched a b z g bit = some (t.bind g) := by
  sorry

theorem gall_valid {α V : Type} [DecidableEq α] {k : Nat} (a b : List (Fin k)) (z : Fin k)
    (full : ∀ i, i ∈ a ++ b ++ [z]) (once : (a ++ b ++ [z]).Nodup)
    (v : V) (child : Fin k → Network α V) (valid : ∀ i, (child i).Valid)
    (disj : ∀ i j, i ≠ j → Disjoint (child i).labels (child j).labels) :
    ∃ f₀ f₁, CommonLevelOne.Tree.gall a b z false = some f₀ ∧ CommonLevelOne.Tree.gall a b z true = some f₁ ∧
      (Network.node k v f₀ f₁ child).Valid := by
  sorry

theorem iso_clades {α : Type} [DecidableEq α] {t u : CommonLevelOne.Tree α} (ht : t.leaves.Nodup)
    (hu : u.leaves.Nodup) :
    CommonLevelOne.Tree.Iso t u ↔ ∀ C, CommonLevelOne.Tree.Clade C t ↔ CommonLevelOne.Tree.Clade C u := by
  sorry

theorem consecutive {α : Type} [DecidableEq α] {C : Finset α} {t : CommonLevelOne.Tree α}
    (hc : CommonLevelOne.Tree.Clade C t) :
    ∃ a b c, t.leaves = a ++ b ++ c ∧ C = b.toFinset := by
  sorry

theorem interval_key {α : Type} [DecidableEq α] {C : Finset α} {t : CommonLevelOne.Tree α}
    (ht : t.leaves.Nodup)
    (hc : CommonLevelOne.Tree.Clade C t) :
    ∃ p : Nat, ∀ D : Finset α, D = C ↔ D.card = C.card ∧
      ∀ x ∈ D, p ≤ t.leaves.idxOf x ∧ t.leaves.idxOf x < p + C.card := by
  sorry

theorem bind_taxa {α β : Type} [DecidableEq α] [DecidableEq β] (t : CommonLevelOne.Tree β)
    (f : β → CommonLevelOne.Tree α) :
    (t.bind f).taxa = CommonLevelOne.Tree.frameSet (fun i => (f i).taxa) t := by
  sorry

theorem bind_valid {α β : Type} [DecidableEq α] [DecidableEq β] (t : CommonLevelOne.Tree β)
    (f : β → CommonLevelOne.Tree α)
    (ht : t.leaves.Nodup) (hf : ∀ i, (f i).leaves.Nodup)
    (hd : ∀ i j, i ≠ j → Disjoint (f i).taxa (f j).taxa) :
    (t.bind f).leaves.Nodup := by
  sorry

theorem bind_clades {α β : Type} [DecidableEq α] [DecidableEq β] (C : Finset α)
    (t : CommonLevelOne.Tree β) (f : β → CommonLevelOne.Tree α) :
    CommonLevelOne.Tree.Clade C (t.bind f) ↔
      (∃ i ∈ t.leaves, CommonLevelOne.Tree.Clade C (f i)) ∨ CommonLevelOne.Tree.frameFork (fun i => (f i).taxa) C t := by
  sorry

theorem fork_spans {α β : Type} [DecidableEq α] [DecidableEq β] (C : Finset α) (t : CommonLevelOne.Tree β)
    (f : β → Finset α)
    (ht : t.leaves.Nodup) (hit : CommonLevelOne.Tree.frameFork f C t) :
    ∃ i j, i ≠ j ∧ f i ⊆ C ∧ f j ⊆ C := by
  sorry

theorem realized_valid {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid) (σ : V → Bool) :
    (N.realize σ).taxa = N.labels ∧ (N.realize σ).leaves.Nodup := by
  sorry

theorem marked {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid) (C : Finset α)
    (σ : V → Bool) :
    N.appears C σ ↔ ∃ u, Network.Mark C σ u N := by
  sorry

theorem mark_local {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid) (C : Finset α)
    (σ : V → Bool)
    (u : Option V) (hu : Network.Mark C σ u N) (τ ρ : V → Bool)
    (same : Atom.vertexValue τ u = Atom.vertexValue ρ u) :
    N.appears C τ ↔ N.appears C ρ := by
  sorry

theorem endpoints {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid) (C : Finset α)
    (σ : V → Bool) (u : Option V) (hu : Network.Mark C σ u N) (τ : V → Bool) :
    N.appears C τ ↔ N.appears C (fun _ => Atom.vertexValue τ u) := by
  sorry

theorem covered {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid) (C : Finset α) :
    N.candidate C ↔ ∃ σ, N.appears C σ := by
  sorry

theorem table {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid) (C : Finset α)
    (σ : V → Bool) (u : Option V) (hu : Network.Mark C σ u N)
    (z o : Bool) (hz : N.appears C (fun _ => false) ↔ z = true)
    (ho : N.appears C (fun _ => true) ↔ o = true) (τ : V → Bool) :
    N.appears C τ ↔ (Atom.mk (if z = o then none else u) z).eval τ = true := by
  sorry

theorem encode {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid) : ∃ L, N.Encodes L := by
  sorry

theorem same_clades {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid)
    (L : Finset α → Atom V) (hL : N.Encodes L) (σ τ : V → Bool) :
    CommonLevelOne.Tree.Iso (N.realize σ) (N.realize τ) ↔ ∀ v, Observed L v → σ v = τ v := by
  sorry

theorem common_clusters {α V I : Type} [DecidableEq α] (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i)) (σ : V → Bool) :
    CommonTree N₀ N σ ↔ ∀ e, (clusterEdges N₀ N L₀ L e).Holds σ := by
  sorry

theorem compare_correct {V : Type} (a b : Atom V) (σ : V → Bool) :
    (Equation.compare a b).Holds σ ↔ a.eval σ = b.eval σ := by
  sorry

theorem eval_realize {α V : Type} (N : Network α V) (tag : α → RState) (σ : V → Bool) :
    CommonLevelOne.Tree.eval tag (N.realize σ) = N.eval tag σ := by
  sorry

theorem queryValid_of_valid {α V : Type} [DecidableEq α] (N : Network α V) (tag : α → RState)
    (valid : N.Valid)
    (tag_disjoint : ∀ a b, a ≠ b → Disjoint (RState.mask (tag a)) (RState.mask (tag b))) :
    N.QueryValid tag := by
  sorry

theorem compile_correct {α V : Type} (N : Network α V) (tag : α → RState) (σ : V → Bool)
    (valid : N.QueryValid tag) : (N.compile tag).eval σ = N.eval tag σ := by
  sorry

theorem same_readout_iff {Q V : Type} (family : Q → Expr V) (σ τ : V → Bool) :
    (∀ q, (family q).eval σ = (family q).eval τ) ↔
      ∀ v, Expr.Active family v → σ v = τ v := by
  sorry

theorem indicator_correct {V : Type} (e : Expr V) (s : RState) (σ : V → Bool) :
    (e.indicator s).eval σ = decide (e.eval σ = s) := by
  sorry

theorem checks_iff {V : Type} (e f : Expr V) (σ : V → Bool) :
    Checks σ e f ↔ e.eval σ = f.eval σ := by
  sorry

theorem common_iff_parity {α V I Q : Type} (N₀ : Network α V) (N : I → Network α V)
    (tags : Q → α → RState) (σ : V → Bool)
    (valid₀ : ∀ q, N₀.QueryValid (tags q))
    (valid : ∀ i q, (N i).QueryValid (tags q)) :
    CommonReadout N₀ N tags σ ↔ ParitySystem N₀ N tags σ := by
  sorry

theorem exists_common_iff_parity {α V I Q : Type} (N₀ : Network α V) (N : I → Network α V)
    (tags : Q → α → RState)
    (valid₀ : ∀ q, N₀.QueryValid (tags q))
    (valid : ∀ i q, (N i).QueryValid (tags q)) :
    (∃ σ, CommonReadout N₀ N tags σ) ↔ ∃ σ, ParitySystem N₀ N tags σ := by
  sorry

theorem common_triples_iff {α V I : Type} [DecidableEq α] (N₀ : Network α V) (N : I → Network α V)
    (valid₀ : N₀.Valid) (valid : ∀ i, (N i).Valid) :
    (∃ σ, CommonReadout N₀ N tripleTag σ) ↔ ∃ σ, ParitySystem N₀ N tripleTag σ := by
  sorry

theorem signedWalk_sound {W V : Type} (E : W → Equation V) (σ : V → Bool)
    (sat : ∀ e, (E e).Holds σ) {u v : Option V} {p : Bool}
    (walk : SignedWalk E u v p) :
    Bool.xor (Atom.vertexValue σ u) (Atom.vertexValue σ v) = p := by
  sorry

theorem odd_closed_walk_obstruction {W V : Type} (E : W → Equation V) (u : Option V)
    (walk : SignedWalk E u u true) : ¬ ∃ σ, ∀ e, (E e).Holds σ := by
  sorry

theorem append_walk {V W : Type} (E : W → Equation V) {u v w : Option V} {p q : Bool}
    (a : SignedWalk E u v p) (b : SignedWalk E v w q) :
    SignedWalk E u w (Bool.xor p q) := by
  sorry

theorem reverse_walk {V W : Type} (E : W → Equation V) {u v : Option V} {p : Bool}
    (a : SignedWalk E u v p) : SignedWalk E v u p := by
  sorry

theorem leader_walk {V W : Type} (E : W → Equation V) (u : Option V) :
    ∃ p, SignedWalk E u (leader E u) p := by
  sorry

theorem leader_none {V W : Type} (E : W → Equation V) : leader E none = none := by
  sorry

theorem common_leader {V W : Type} (E : W → Equation V) {u v : Option V} {p : Bool}
    (walk : SignedWalk E u v p) : leader E u = leader E v := by
  sorry

theorem feasible_iff_balanced {V W : Type} (E : W → Equation V) :
    (∃ σ, Feasible E σ) ↔ Balanced E := by
  sorry

theorem joint_iff_balanced {α V I : Type} [DecidableEq α] (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i)) :
    (∃ σ, CommonTree N₀ N σ) ↔ Balanced (clusterEdges N₀ N L₀ L) := by
  sorry

theorem flip_feasible {V W : Type} (E : W → Equation V) (σ : V → Bool) (sat : Feasible E σ)
    (f : Option V → Bool) (fixed : f none = false) :
    Feasible E (flipBy E σ f) := by
  sorry

theorem flip_complete {V W : Type} (E : W → Equation V) (σ τ : V → Bool)
    (hs : Feasible E σ) (ht : Feasible E τ) :
    ∃ f, f none = false ∧ τ = flipBy E σ f := by
  sorry

theorem laminar {α : Type} [DecidableEq α] {C D : Finset α} {t : CommonLevelOne.Tree α}
    (ht : t.leaves.Nodup)
    (hc : CommonLevelOne.Tree.Clade C t) (hd : CommonLevelOne.Tree.Clade D t) : ¬ Crossing C D := by
  sorry

theorem crossing_variable {α V : Type} [DecidableEq α] (N : Network α V) (valid : N.Valid)
    (L : Finset α → Atom V) (h : N.Encodes L)
    (C D : Finset α) (cross : Crossing C D)
    (mayC : ∃ σ, N.appears C σ) (mayD : ∃ σ, N.appears D σ) :
    (L C).vertex = (L D).vertex := by
  sorry

theorem gall_connected {α V : Type} [DecidableEq α] (L : Finset α → Atom V) (shape : GallClades L) :
    ConnectedChanges L := by
  sorry

theorem share_projection {α V : Type} [DecidableEq α] (N₀ N : Network α V) (v₀ : N₀.Valid) (vn : N.Valid)
    (L₀ L : Finset α → Atom V) (h₀ : N₀.Encodes L₀) (h : N.Encodes L)
    (conn : ConnectedChanges L) (P : (V → Bool) → Prop)
    (supported : ∀ σ, P σ → ∃ τ, CommonLevelOne.Tree.Iso (N₀.realize σ) (N.realize τ))
    (σ : V → Bool) (hs : P σ) (ρ : V → Bool) (mix : Projection P ρ) :
    ∃ τ, CommonLevelOne.Tree.Iso (N₀.realize ρ) (N.realize τ) := by
  sorry

theorem shared_face {α V I : Type} [DecidableEq α] (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid)
    (vn : ∀ i, (N i).Valid) (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (conn : ∀ i, ConnectedChanges (L i))
    (σ : V → Bool) (hs : Shared N₀ N σ) (ρ : V → Bool) :
    Shared N₀ N ρ ↔ Projection (Shared N₀ N) ρ := by
  sorry

theorem gall_face {α V I : Type} [DecidableEq α] (N₀ : Network α V) (N : I → Network α V) (v₀ : N₀.Valid)
    (vn : ∀ i, (N i).Valid) (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (shape : ∀ i, GallClades (L i))
    (σ : V → Bool) (hs : Shared N₀ N σ) (ρ : V → Bool) :
    Shared N₀ N ρ ↔ Projection (Shared N₀ N) ρ := by
  sorry

theorem readout_count {V W : Type} [Finite V] {B : Type} (E : W → Equation V)
    (see : V → Prop) (read : (V → Bool) → B) (σ : V → Bool) (hs : Feasible E σ)
    (faithful : ∀ x y, read x = read y ↔ ∀ v, see v → x v = y v) :
    Nat.card {b : B // ∃ τ, Feasible E τ ∧ read τ = b} =
      2 ^ Nat.card (FreeVisible E see) := by
  sorry

theorem distinct_common_count {α V I : Type} [DecidableEq α] [Finite V]
    (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (σ : V → Bool) (hs : CommonTree N₀ N σ) :
    Nat.card {b : Finset α → Prop //
      ∃ τ, CommonTree N₀ N τ ∧ (fun C => N₀.appears C τ) = b} =
        2 ^ Nat.card (FreeVisible (clusterEdges N₀ N L₀ L) (Observed L₀)) := by
  sorry

theorem minimum_cost {V W : Type} (E : W → Equation V) (σ : V → Bool) (sat : Feasible E σ)
    (cost : V → Bool → ℚ) (S : Finset V) :
    Feasible E (flipBy E σ (cheapest E σ cost S)) ∧
    ∀ τ, Feasible E τ →
      (∑ v ∈ S, cost v (flipBy E σ (cheapest E σ cost S) v)) ≤ ∑ v ∈ S, cost v (τ v) := by
  sorry

theorem least_cost {α V I : Type} [DecidableEq α] (N₀ : Network α V) (N : I → Network α V)
    (v₀ : N₀.Valid) (v : ∀ i, (N i).Valid)
    (L₀ : Finset α → Atom V) (L : I → Finset α → Atom V)
    (h₀ : N₀.Encodes L₀) (h : ∀ i, (N i).Encodes (L i))
    (σ : V → Bool) (hs : CommonTree N₀ N σ)
    (cost : V → Bool → ℚ) (S : Finset V) :
    let E := clusterEdges N₀ N L₀ L
    let out := flipBy E σ (cheapest E σ cost S)
    CommonTree N₀ N out ∧
      ∀ τ, CommonTree N₀ N τ → (∑ v ∈ S, cost v (out v)) ≤ ∑ v ∈ S, cost v (τ v) := by
  sorry

end CommonLevelOneChallenge
