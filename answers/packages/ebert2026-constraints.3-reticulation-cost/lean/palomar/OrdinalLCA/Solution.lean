module

public import OrdinalLCA

open scoped Classical

public section

namespace OrdinalLCAChallenge

open OrdinalLCA Finset

theorem merge_mass {m w : ℕ} (degree : Fin m → ℕ)
    (hsources : (Finset.univ.filter fun v => degree v = 0).card = w)
    (hedges : (∑ v, degree v) = m - 1) (hnonempty : 0 < m) :
    (∑ v, (degree v - 1)) = w - 1 := by
  exact OrdinalLCA.merge_mass degree hsources hedges hnonempty

theorem adjacent_interval_endpoint {V : Type} [PartialOrder V] (layer : Set V)
    (antichain : ∀ a ∈ layer, ∀ b ∈ layer, a ≤ b → a = b)
    (target v : V) (target_mem : target ∈ layer)
    (upper : target ≤ v) (lower : ∃ a ∈ layer, v ≤ a) :
    v = target := by
  exact OrdinalLCA.adjacent_interval_endpoint layer antichain target v target_mem upper lower

theorem guard_budget {h g : ℕ} (width : Fin h → ℕ)
    (assigned : (Σ i : Fin h, Fin (width i - 2)) ↪ Fin g) :
    guardBound width ≤ g := by
  exact OrdinalLCA.guard_budget width assigned

theorem native_normal_iff_guards {h g : ℕ} (width : Fin h → ℕ)
    (nonempty : 0 < h) (positive : ∀ i, 0 < width i) :
    NativeNormal width g ↔ guardBound width ≤ g := by
  exact OrdinalLCA.native_normal_iff_guards width nonempty positive

theorem normal_sharp {h g : ℕ} (width : Fin h → ℕ)
    (nonempty : 0 < h) (positive : ∀ i, 0 < width i) (hg : guardBound width ≤ g) :
    ∃ (n : ℕ) (root : Fin n) (E : Edges n)
      (label : Leaf width g ↪ Fin n) (u : (i : Fin h) → Fin (width i) → Fin n),
      BinaryNormal E root ∧ specified E label u ∧ (hybrids E).card = reticulationBound width := by
  exact OrdinalLCA.normal_sharp width nonempty positive hg

theorem binary_lower {n h g : ℕ} (width : Fin h → ℕ) (positive : ∀ i, 0 < width i)
    (E : Edges n) (top : Topological E) (degree : ∀ v, indegree E v ≤ 2)
    (label : Leaf width g ↪ Fin n)
    (u : (i : Fin h) → Fin (width i) → Fin n) (hs : specified E label u) :
    reticulationBound width ≤ (hybrids E).card ∧
    (TreeChild E → guardBound width ≤ g) := by
  exact OrdinalLCA.binary_lower width positive E top degree label u hs

theorem binary_balance {n : ℕ} (E : Edges n) (root : Fin n) (h : BinaryNormal E root) :
    2 * (univ.filter (fun v => outdegree E v = 0)).card + 2 * (hybrids E).card = n+1 := by
  exact OrdinalLCA.binary_balance E root h

theorem packing_costs {n h : ℕ} (E : Edges n) (top : Topological E)
    (s : Fin h → Finset (Fin n)) (z : Fin h → Fin n)
    (anti : ∀ i, separate E (s i)) (common : ∀ i, ∀ a ∈ s i, Below E (z i) a)
    (apart : ∀ i j, i < j → ∀ a ∈ s j, Below E (z i) a → z i = a) :
    (∑ i, ((s i).card - 1)) ≤ branchMass E ∧
    ∀ cap : ℕ, 2 ≤ cap → (∀ v, indegree E v ≤ cap) →
      (∑ i, mergerQuota cap (s i).card) ≤ (hybrids E).card := by
  exact OrdinalLCA.packing_costs E top s z anti common apart

theorem ordinal_lower {n h g : ℕ} (width : Fin h → ℕ) (positive : ∀ i, 0 < width i)
    (E : Edges n) (top : Topological E) (label : Leaf width g ↪ Fin n)
    (u : (i : Fin h) → Fin (width i) → Fin n) (hs : specified E label u) :
    reticulationBound width ≤ branchMass E ∧
    ∀ cap : ℕ, 2 ≤ cap → (∀ v, indegree E v ≤ cap) →
      (∑ i, mergerQuota cap (width i)) ≤ (hybrids E).card := by
  exact OrdinalLCA.ordinal_lower width positive E top label u hs

theorem capped_guards {n h g : ℕ} (width : Fin h → ℕ)
    (E : Edges n) (top : Topological E) (tree : TreeChild E)
    (label : Leaf width g ↪ Fin n) (u : (i : Fin h) → Fin (width i) → Fin n)
    (hs : specified E label u) (cap : ℕ) (hc : 2 ≤ cap) (degree : ∀ v, indegree E v ≤ cap) :
    (∑ i, guardQuota cap (width i)) ≤ g := by
  exact OrdinalLCA.capped_guards width E top tree label u hs cap hc degree

theorem compact_network {X P : Type} [Fintype X] [Nonempty X] [Fintype P]
    (Q : Problem X P) {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) :
    ∃ (m : ℕ) (G : Edges m) (l : X ↪ Fin m),
      m ≤ modelSize X P ∧ network Q G l ∧ phylo G := by
  exact OrdinalLCA.compact_network Q E label h

theorem phylo_order {X P : Type} [Fintype X] (Q : Problem X P) {n : ℕ}
    (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) (hg : phylo E) :
    n ≤ 2 * (Fintype.card X + branchMass E) - 1 := by
  exact OrdinalLCA.phylo_order Q E label h hg

theorem finite_budget {X P : Type} [Fintype X] [Nonempty X] [Fintype P]
    (Q : Problem X P) (budget : ℕ) : feasible Q budget ↔ bounded Q budget := by
  exact OrdinalLCA.finite_budget Q budget

theorem minimum_excess {X P : Type} [Fintype X] [Nonempty X] [Fintype P]
    (Q : Problem X P) {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) :
    ∃ b ≤ modelSize X P ^ 2, bounded Q b ∧ ∀ k, feasible Q k ↔ b ≤ k := by
  exact OrdinalLCA.minimum_excess Q E label h

theorem block_upper {X P : Type} [Fintype X] [Fintype P] [Nonempty X] (Q : Problem X P)
    {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) (s : ℕ) (hs : 0 < s) :
    feasible Q (blockBound (modelSize X P) s) := by
  exact OrdinalLCA.block_upper Q E label h s hs

theorem cost_entropy {X P J : Type} [Fintype X] [Fintype J] (F : J → Problem X P)
    (budget : ℕ) (h : ∀ j, feasible (F j) budget)
    (hd : ∀ j k n (E : Edges n) (l : X ↪ Fin n), network (F j) E l → network (F k) E l → j = k) :
    Fintype.card J ≤ entropyBound (Fintype.card X) budget := by
  exact OrdinalLCA.cost_entropy F budget h hd

theorem table_realizable {r : ℕ} (A : Square r) (mode : Mode) :
    ∃ (n : ℕ) (E : Edges n) (l : Taxa r ↪ Fin n), network (table A mode) E l := by
  exact OrdinalLCA.table_realizable A mode

theorem table_lower (r budget : ℕ) (mode : Mode)
    (h : entropyBound (2*r + 1) budget < 2^(r*r)) :
    ∃ A : Square r, ¬ feasible (table A mode) budget ∧
      ∀ s, 0 < s → feasible (table A mode) (blockBound (6*r+2) s) := by
  exact OrdinalLCA.table_lower r budget mode h

theorem support_upper {X P : Type} [Fintype X] [Fintype P] [Nonempty X] (Q : Problem X P)
    {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) (s : ℕ) (hs : 0 < s)
    (hm : 4^s ≤ modelSize X P) : feasible Q (24 * modelSize X P ^ 2 / s) := by
  exact OrdinalLCA.support_upper Q E label h s hs hm

theorem support_lower (mode : Mode) (s : ℕ) (hs : 6 ≤ s) :
    ∃ A : Square (4^s),
      ¬ feasible (table A mode) (4^s * 4^s / (96*s)) ∧
      feasible (table A mode) (24 * (6*4^s+2)^2 / s) := by
  exact OrdinalLCA.support_lower mode s hs

theorem scale_upper {X P : Type} [Fintype X] [Fintype P] [Nonempty X] (Q : Problem X P)
    {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label)
    (m : ℕ) (hm : 4 ≤ m) (hM : modelSize X P ≤ m) :
    feasible Q (24*m^2 / Nat.log 4 m) := by
  exact OrdinalLCA.scale_upper Q E label h m hm hM

theorem scale_lower (mode : Mode) (m : ℕ) (hm : 6*4^6+2 ≤ m) :
    ∃ (r : ℕ) (A : Square r), 6*r+2 ≤ m ∧ m < 24*r+2 ∧
      ¬ feasible (table A mode) ((m-2)^2 / (55296 * Nat.log 4 m)) ∧
      feasible (table A mode) (24*m^2 / Nat.log 4 m) := by
  exact OrdinalLCA.scale_lower mode m hm

end OrdinalLCAChallenge
