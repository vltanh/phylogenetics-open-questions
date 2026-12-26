import SteinerRealization.Defs

/-!
The new transport theorem is proved from literal tree recursion.  The only
external mathematical input to the final theorem is `PairwiseSparsifier`.
No `axiom`, `sorry`, `admit`, or oracle tactic is used.
-/

namespace SteinerRealization

open Finset
open scoped BigOperators

namespace Connector

variable {V : Type*} [DecidableEq V]

theorem count_identity (t : Connector V) : t.branchCount + 1 = t.leafCount := by
  induction t with
  | leaf v => simp [branchCount, leafCount]
  | fork v l r hl hr =>
    simp only [branchCount, leafCount]
    omega

theorem branches_card_le (t : Connector V) : t.branches.card ≤ t.branchCount := by
  induction t with
  | leaf v => simp [branches, branchCount]
  | fork v l r hl hr =>
    simp only [branches, branchCount]
    have hi := Finset.card_insert_le v (l.branches ∪ r.branches)
    have hu := Finset.card_union_le l.branches r.branches
    omega

theorem nodes_eq (t : Connector V) : t.nodes = t.leaves ∪ t.branches := by
  induction t with
  | leaf v => simp [nodes, leaves, branches]
  | fork v l r hl hr =>
    simp only [nodes, leaves, branches, hl, hr]
    ext x
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto

theorem cost_mono (t : Connector V) (S : Finset V)
    (d e : V → V → ℝ)
    (hde : ∀ u ∈ S, ∀ v ∈ S, d u v ≤ e u v) :
    ∀ p ∈ S, t.nodes ⊆ S → t.cost d p ≤ t.cost e p := by
  induction t with
  | leaf v =>
    intro p hp ht
    exact hde p hp v (ht (by simp [nodes]))
  | fork v l r hl hr =>
    intro p hp ht
    have hv : v ∈ S := ht (by simp [nodes])
    have hls : l.nodes ⊆ S := by
      intro x hx
      exact ht (by simp [nodes, hx])
    have hrs : r.nodes ⊆ S := by
      intro x hx
      exact ht (by simp [nodes, hx])
    have h₁ := hde p hp v hv
    have h₂ := hl v hv hls
    have h₃ := hr v hv hrs
    simp only [cost]
    linarith

theorem cost_congr (t : Connector V) (S : Finset V)
    (d e : V → V → ℝ)
    (hde : ∀ u ∈ S, ∀ v ∈ S, d u v = e u v)
    (p : V) (hp : p ∈ S) (ht : t.nodes ⊆ S) :
    t.cost d p = t.cost e p := by
  apply le_antisymm
  · exact cost_mono t S d e (fun u hu v hv => (hde u hu v hv).le) p hp ht
  · exact cost_mono t S e d (fun u hu v hv => (hde u hu v hv).ge) p hp ht

end Connector

variable {V : Type*} [DecidableEq V]

namespace Witness

theorem internal_card_le {A : Finset V} (t : Witness A) :
    t.internal.card ≤ A.card - 2 := by
  have hc := t.body.count_identity
  have hb := t.body.branches_card_le
  have he := Finset.card_erase_of_mem t.root_mem
  have ha := t.leafCount_eq
  unfold internal
  omega

theorem internal_subset_sites {A : Finset V} (t : Witness A) :
    t.internal ⊆ t.sites := by
  intro x hx
  have hn : x ∈ t.body.nodes := by
    rw [t.body.nodes_eq]
    exact Finset.mem_union_right _ hx
  exact Finset.mem_insert_of_mem hn

theorem sites_subset {A W : Finset V} (t : Witness A)
    (hA : A ⊆ W) (hB : t.internal ⊆ W) : t.sites ⊆ W := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hA t.root_mem
  · rw [t.body.nodes_eq, t.leaves_eq] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hA (Finset.mem_of_mem_erase hx)
    · exact hB hx

theorem weight_mono {A S : Finset V} (t : Witness A)
    (d e : V → V → ℝ)
    (hde : ∀ u ∈ S, ∀ v ∈ S, d u v ≤ e u v)
    (ht : t.sites ⊆ S) : t.weight d ≤ t.weight e := by
  apply Connector.cost_mono t.body S d e hde t.root
  · exact ht (Finset.mem_insert_self _ _)
  · intro x hx
    exact ht (Finset.mem_insert_of_mem hx)

theorem weight_congr {A S : Finset V} (t : Witness A)
    (d e : V → V → ℝ)
    (hde : ∀ u ∈ S, ∀ v ∈ S, d u v = e u v)
    (ht : t.sites ⊆ S) : t.weight d = t.weight e := by
  apply Connector.cost_congr t.body S d e hde t.root
  · exact ht (Finset.mem_insert_self _ _)
  · intro x hx
    exact ht (Finset.mem_insert_of_mem hx)

end Witness

variable {I : Type*} [Fintype I]

theorem protected_card_le (X : Finset V) (A : I → Finset V)
    (w : ∀ i, Witness (A i)) :
    (protectedSites X A w).card ≤ protectionSize X A := by
  classical
  have hu := Finset.card_union_le X
    (Finset.univ.biUnion (fun i => (w i).internal))
  have hb : (Finset.univ.biUnion (fun i => (w i).internal)).card ≤
      ∑ i, (w i).internal.card := Finset.card_biUnion_le
  have hw : (∑ i, (w i).internal.card) ≤ ∑ i, ((A i).card - 2) := by
    apply Finset.sum_le_sum
    intro i _
    exact (w i).internal_card_le
  unfold protectedSites protectionSize
  omega

theorem witnesses_protected (X : Finset V) (A : I → Finset V)
    (w : ∀ i, Witness (A i)) (hA : ∀ i, A i ⊆ X) :
    ∀ i, (w i).sites ⊆ protectedSites X A w := by
  classical
  intro i
  apply (w i).sites_subset
  · intro x hx
    exact Finset.mem_union_left _ (hA i hx)
  · intro x hx
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

theorem protection_subset (X : Finset V) (A : I → Finset V)
    (w : ∀ i, Witness (A i)) (N : Network V)
    (hX : X ⊆ N.sites) (hw : ∀ i, (w i).sites ⊆ N.sites) :
    protectedSites X A w ⊆ N.sites := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hX hx
  · rcases Finset.mem_biUnion.mp hx with ⟨i, _, hi⟩
    exact hw i ((w i).internal_subset_sites hi)

/-- The literal transport theorem: new-site distances never decrease, and each
    old optimal witness uses only sites on which pair distances are unchanged. -/
theorem transport_realizes (N M : Network V) (A : I → Finset V) (D : I → ℝ)
    (W : Finset V) (hN : Realizes N A D) (hp : PairwiseReduction N M W)
    (w : ∀ i, Witness (A i))
    (hs : ∀ i, (w i).sites ⊆ W)
    (hc : ∀ i, (w i).weight N.distance = D i) : Realizes M A D := by
  constructor
  · intro i t ht
    have hn : t.sites ⊆ N.sites := ht.trans hp.surviving
    exact (hN.lower i t hn).trans
      (t.weight_mono N.distance M.distance hp.noncontracting ht)
  · intro i
    refine ⟨w i, (hs i).trans hp.kept, ?_⟩
    exact ((w i).weight_congr N.distance M.distance hp.dist_eq (hs i)).symm.trans (hc i)

theorem pairBudget_mono : Monotone pairBudget := by
  intro a b hab
  dsimp [pairBudget]
  gcongr

/-- The exponential verifier terms are polynomial in an explicit table
    containing every terminal subset through size `r`.  The two hypotheses
    expose the elementary subset-counting facts used by the application. -/
theorem explicit_table_arithmetic (q r : ℕ)
    (hsubsets : 2 ^ r - r - 1 ≤ q) (hsizes : r - 1 ≤ q) :
    2 ^ r ≤ 2 * (q + 1) ∧ 3 ^ r ≤ 4 * (q + 1) ^ 2 := by
  have htwo : 2 ^ r ≤ 2 * (q + 1) := by omega
  refine ⟨htwo, ?_⟩
  calc
    3 ^ r ≤ (2 ^ 2) ^ r := by gcongr <;> norm_num
    _ = (2 ^ r) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 r]
    _ ≤ (2 * (q + 1)) ^ 2 := by gcongr
    _ = 4 * (q + 1) ^ 2 := by ring

/-- Main theorem, parameterized only by the published pairwise sparsifier. -/
theorem finite_realization_reduction
    (Allowed : Network V → Prop) (pairwise : PairwiseSparsifier Allowed)
    (N : Network V) (hAllowed : Allowed N)
    (X : Finset V) (A : I → Finset V) (D : I → ℝ)
    (hXne : X.Nonempty) (hX : X ⊆ N.sites) (hA : ∀ i, A i ⊆ X)
    (hN : Realizes N A D) :
    ∃ M, Allowed M ∧ Realizes M A D ∧
      M.totalLength ≤ N.totalLength ∧
      M.sites.card ≤ pairBudget (protectionSize X A) := by
  classical
  choose w hw hc using hN.attained
  let W := protectedSites X A w
  have hWne : W.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    exact ⟨x, Finset.mem_union_left _ hx⟩
  have hW : W ⊆ N.sites := protection_subset X A w N hX hw
  obtain ⟨M, hM, hp, hb⟩ := pairwise N hAllowed W hWne hW
  refine ⟨M, hM, ?_, hp.length_le, ?_⟩
  · exact transport_realizes N M A D W hN hp w
      (witnesses_protected X A w hA) hc
  · exact hb.trans (pairBudget_mono (protected_card_le X A w))

end SteinerRealization
