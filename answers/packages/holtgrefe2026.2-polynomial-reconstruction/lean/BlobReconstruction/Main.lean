module

public import BlobReconstruction.Wedge
public import BlobReconstruction.Basic
public import BlobReconstruction.Augment
public import BlobReconstruction.Cycle
public import BlobReconstruction.View
public import BlobReconstruction.Charge
public import BlobReconstruction.Lower

@[expose] public noncomputable section

open BlobReconstruction Finset

namespace BlobReconstructionResults

/-- `lem:expose` Edge coverage implies connectivity of the intersection graph. -/
theorem cycle_intersection {V J : Type*} (T : SimpleGraph V) (ht : T.Connected)
    (ring : J → Set V) (ne : ∀ i, (ring i).Nonempty)
    (cover : ∀ u v, T.Adj u v → ∃ i, u ∈ ring i ∧ v ∈ ring i)
    (i j : J) :
    Relation.ReflTransGen (fun a b => (ring a ∩ ring b).Nonempty) i j := by
  exact BlobReconstructionProof.cycle_intersection T ht ring ne cover i j

/-- `lem:expose` The rooted path union to another leaf contains both arms of the cycle. -/
theorem excellent_paths {V : Type*} (E : V → V → Prop)
    (num : V → ℕ) (inc : ∀ u v, E u v → num u < num v)
    (r a b z : V) (T A B Z : Set V) (H F G J : Set (V × V))
    (trunk : Leg E r a T H) (p : Leg E a b A F) (q : Leg E a b B G)
    (sep : ∀ x ∈ A, x ∈ B → x = b)
    (other : Leg E r z Z J) (away : b ≠ r ∧ b ∉ Z) :
    F ∪ G ⊆ wedges E b z := by
  exact BlobReconstructionProof.excellent_paths E num inc r a b z T A B Z H F G J trunk p q sep other away

/-- `lem:expose` A parallel pair ending in a pendant terminal contradicts the cut condition. -/
theorem terminal_no_parallel {V : Type*} (T : SimpleGraph V)
    (bridgeless : ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty →
      ∀ u ∈ A, ∀ v ∉ A, T.Adj u v → ∃ a ∈ A, ∃ b ∉ A, T.Adj a b ∧ (a ≠ u ∨ b ≠ v))
    (r p z : V) (hr : z ≠ r) (hz : z ≠ p)
    (out : ∃ u ∈ ({r,p} : Set V), ∃ v ∉ ({r,p} : Set V), T.Adj u v)
    (singleParent : ∀ b, T.Adj r b → b = p)
    (trivalent : ∀ b c, T.Adj p b → T.Adj p c → b ≠ r → c ≠ r → b = c) : False := by
  exact BlobReconstructionProof.terminal_no_parallel T bridgeless r p z hr hz out singleParent trivalent

/-- `lem:augment` A stable set covers the terminal labels and parallel pairs. -/
theorem rank_closure {X J : Type*} [DecidableEq X] (U A : Finset X)
    (rank : Finset X → ℕ) (h : Exposure U rank J)
    (sub : A ⊆ U) (large : 3 ≤ A.card)
    (stable : ∀ y ∈ U, rank (insert y A) ≤ rank A) :
    (∀ i, h.terminal i ∈ A) ∧ (∀ B ∈ h.pairs, (A ∩ B).Nonempty) ∧ rank A = rank U := by
  exact BlobReconstructionProof.rank_closure U A rank h sub large stable

/-- `lem:augment` Greedy scans reach full rank with a bounded seed. -/
theorem greedy_seed {X J : Type*} [DecidableEq X] (U A : Finset X)
    (rank : Finset X → ℕ) (h : Exposure U rank J)
    (sub : A ⊆ U) (large : 3 ≤ A.card) (k : ℕ) (bound : rank U ≤ k) :
    A ⊆ greedy U rank A k ∧ greedy U rank A k ⊆ U ∧
    (greedy U rank A k).card ≤ A.card + k ∧ rank (greedy U rank A k) = rank U := by
  exact BlobReconstructionProof.greedy_seed U A rank h sub large k bound

/-- `lem:augment` Edge coverage on the core supplies the connectivity for greedy seeding. -/
theorem core_seed {X J V : Type*} [DecidableEq X] (U A : Finset X)
    (rank : Finset X → ℕ) (h : CycleData U rank J)
    (T : SimpleGraph V) (ht : T.Connected) (ring : J → Set V)
    (ne : ∀ i, (ring i).Nonempty) (meet : ∀ i j, (ring i ∩ ring j).Nonempty → h.meet i j)
    (cover : ∀ u v, T.Adj u v → ∃ i, u ∈ ring i ∧ v ∈ ring i)
    (sub : A ⊆ U) (large : 3 ≤ A.card) (k : ℕ) (bound : rank U ≤ k) :
    A ⊆ greedy U rank A k ∧ greedy U rank A k ⊆ U ∧
    (greedy U rank A k).card ≤ A.card + k ∧ rank (greedy U rank A k) = rank U := by
  have con (i j : J) : Relation.ReflTransGen h.meet i j := by
    induction cycle_intersection T ht ring ne cover i j with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (meet _ _ step)
  exact greedy_seed U A rank ⟨h,con⟩ sub large k bound

/-- `lem:guard` The new label alone detects a promotion under the old rank bounds. -/
theorem guard_rank {X J : Type*} [DecidableEq X] (U A : Finset X) (x : X)
    (rank : Finset X → ℕ) (h : Exposure U rank J)
    (sub : A ⊆ U) (large : 3 ≤ A.card) (hx : x ∈ U)
    (old : ∀ y ∈ U, y ≠ x → rank (insert y A) ≤ rank A) :
    rank A < rank U ↔ rank A < rank (insert x A) := by
  refine ⟨fun hlt => ?_, fun hlt => hlt.trans_le (h.bounded _ (insert_subset hx sub))⟩
  by_contra! hn
  apply hlt.ne
  apply (rank_closure U A rank h sub large _).2.2
  intro y hy
  by_cases he : y = x
  · simpa [he] using hn
  exact old y hy he

/-- `lem:insert` Suppression of the subdivision recovers the mixed edge set. -/
theorem suppress_inserted_leaf (edges : Finset Edge) (atEdge : Edge) (w x : ℕ)
    (hin : atEdge ∈ edges)
    (hfresh : ∀ e ∈ edges, match e with
      | .undirected a b => w ≠ a ∧ w ≠ b ∧ x ≠ a ∧ x ≠ b
      | .arc a b => w ≠ a ∧ w ≠ b ∧ x ≠ a ∧ x ≠ b)
    (_hnew : w ≠ x) :
    suppressInsertion (insertedEdges edges atEdge w x) atEdge w x = edges := by
  exact BlobReconstructionProof.suppress_inserted_leaf edges atEdge w x hin hfresh _hnew

/-- `lem:insert` Losing total rank on deletion forces strict growth for each affected piece. -/
theorem local_growth (old : List (ℕ × ℕ)) (r : ℕ)
    (loss : (old.map Prod.snd).sum < r) : ∀ p ∈ old, p.2 < r := by
  intro p hp
  exact lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map_of_mem hp)) loss

/-- `lem:balance` The distance minimizer halves all branch masses. -/
theorem tree_centroid {V C : Type*} [Fintype V] (T : SimpleGraph V)
    (ht : T.IsTree) (S : Finset C) (place : C → V) :
    ∃ v, ∀ w, T.Adj v w →
      2 * (S.filter fun c => T.dist (place c) w < T.dist (place c) v).card ≤ S.card := by
  exact BlobReconstructionProof.tree_centroid T ht S place

/-- `lem:balance` A median key bounds both strict tails. -/
theorem side_median {C : Type*} (S : Finset C) (hs : S.Nonempty) (key : C → ℕ) :
    ∃ x ∈ S, 2 * (S.filter fun c => key c < key x).card ≤ S.card ∧
      2 * (S.filter fun c => key x < key c).card ≤ S.card := by
  exact BlobReconstructionProof.side_median S hs key

/-- `lem:balance` An adaptive tree identifies a token under set-valued observations. -/
theorem adaptive_halving {C Q O : Type*} (S : Finset C) (hs : S.Nonempty)
    (allows : C → Q → O → Prop)
    [∀ q o, DecidablePred (fun c => allows c q o)]
    (halve : ∀ A ⊆ S, 1 < A.card → ∃ q, ∀ o, 2 * (A.filter fun c => allows c q o).card ≤ A.card) :
    ∃ t : Strategy C Q O, t.within (Nat.clog 2 S.card) ∧
      ∀ c ∈ S, ∀ oracle : Q → O, (∀ q, allows c q (oracle q)) → t.output oracle = c := by
  exact BlobReconstructionProof.adaptive_halving S hs allows halve

/-- `lem:balance` A tree with ordered directions admits logarithmic search given the local probes. -/
theorem guarded_search {V C Q O I : Type*} [Fintype V] [DecidableEq I]
    (T : SimpleGraph V) (ht : T.IsTree) (place : C → V)
    (side : V → C → I) (key : V → C → ℕ)
    (S : Finset C) (hs : S.Nonempty)
    (allows : C → Q → O → Prop) [∀ q o, DecidablePred (fun c => allows c q o)]
    (probe : ∀ A ⊆ S, 1 < A.card → ∀ v (cut : I → ℕ),
      ∃ q, ∀ o, let F := A.filter fun c => allows c q o
        F.card ≤ 1 ∨
        (∃ w, T.Adj v w ∧ ∀ c ∈ F, T.dist (place c) w < T.dist (place c) v) ∨
        (∃ i, (∀ c ∈ F, side v c = i ∧ key v c < cut i) ∨
          (∀ c ∈ F, side v c = i ∧ cut i < key v c))) :
    ∃ t : Strategy C Q O, t.within (Nat.clog 2 S.card) ∧
      ∀ c ∈ S, ∀ oracle : Q → O, (∀ q, allows c q (oracle q)) → t.output oracle = c := by
  exact BlobReconstructionProof.guarded_search T ht place side key S hs allows probe

/-- `lem:tokens` Edge counts from degree and cycle rank. -/
theorem edge_count (leaves inner edges rank : ℕ)
    (degrees : 2 * edges = leaves + 3 * inner)
    (cycles : edges + 1 = leaves + inner + rank) :
    edges = 2 * leaves + 3 * rank - 3 ∧ edges - leaves = leaves + 3 * rank - 3 := by
  exact BlobReconstructionProof.edge_count leaves inner edges rank degrees cycles

/-- `lem:tokens` A linear bound on the number of possible locations. -/
theorem atom_count (n e : ℕ) (parts : List (ℕ × ℕ))
    (size : n = (parts.map mass).sum + 2) (tree : e + 1 = parts.length + n)
    (valid : ∀ b ∈ parts, 3 ≤ b.1 ∧ b.2 ≤ 3) :
    e + (parts.map fun b => 1 + (b.1 + 3*b.2 - 3)).sum ≤ 12 * n := by
  exact BlobReconstructionProof.atom_count n e parts size tree valid

/-- `lem:tokens` The sum of rebuilt degrees is paid for by rank increases. -/
theorem update_cost (k : ℕ) (parts : List (ℕ × ℕ)) (rounds bill : ℕ)
    (run : Updates k parts rounds bill) :
    bill ≤ 3 * (parts.map (reserve k)).sum + 3 * (k + 1) * rounds := by
  exact BlobReconstructionProof.update_cost k parts rounds bill run

/-- `lem:tokens` An update classified by the sum of the old ranks gives a valid transfer. -/
theorem update_step (k : ℕ) (old rest : List (ℕ × ℕ)) (new : ℕ × ℕ) (m n : ℕ)
    (positive : 3 ≤ new.1) (join : mass new = (old.map mass).sum + 1)
    (classification : old = [((new.1 - 1), new.2)] ∨ old = [] ∨ (old.map Prod.snd).sum < new.2)
    (bound : new.2 ≤ k) (next : Updates k (new :: rest) m n) :
    Updates k (old ++ rest) (m+1)
      (n + (if old = [((new.1 - 1), new.2)] then 0 else new.1)) := by
  refine .extend old rest new m n positive join ?_ bound next
  rcases classification with eq | empty | loss
  · exact .inl eq
  · simp [empty]
  · exact .inr (local_growth old new.2 loss)

/-- `thm:main` Amortized query bound for updates with the stated per-update cost. -/
theorem total_cost (k n rounds bill unit cost : ℕ) (hr : rounds ≤ n)
    (run : Updates k [] rounds bill)
    (bound : cost ≤ unit * (1 + Nat.clog 2 (12*n)) * (rounds + bill)) :
    cost ≤ unit * (1 + Nat.clog 2 (12*n)) * ((3*k + 4)*n) := by
  apply bound.trans
  apply Nat.mul_le_mul_left
  have h := update_cost k [] rounds bill run
  simp only [List.map_nil, List.sum_nil, mul_zero, zero_add] at h
  have := Nat.mul_le_mul_left (3 * (k+1)) hr
  nlinarith

/-- `thm:main` Full-rank seeds, correct strategies and their combined budget along a trace. -/
theorem reconstruction_plan (k n rounds bill s m : ℕ) (hr : rounds ≤ n)
    (run : Updates k [] rounds bill) (seeds : Fin s → SeedTask k)
    (ports : ∑ i, (seeds i).labels.card ≤ bill)
    (sites : Fin m → SearchSite n) (hm : m ≤ rounds + bill) :
    (∀ i, let p := seeds i
      (greedy p.labels p.rank p.triple k).card ≤ 3 + k ∧
        p.rank (greedy p.labels p.rank p.triple k) = p.rank p.labels) ∧
    (∃ t : (i : Fin m) → Strategy (sites i).C (sites i).Q (sites i).O,
      ∀ i, (sites i).succeeds (t i)) ∧
    (k+1) * (∑ i, (seeds i).labels.card) + (rounds + bill) +
        (∑ i, Nat.clog 2 (sites i).live.card) ≤
      (k+2+Nat.clog 2 (12*n)) * ((3*k+4)*n) := by
  classical
  refine ⟨fun i => ?_, ?_, ?_⟩
  · let p := seeds i
    obtain ⟨_,_,hs,hf⟩ := greedy_seed p.labels p.triple p.rank p.exposure p.sub p.three.ge k p.level
    rw [p.three] at hs
    exact ⟨hs,hf⟩
  · have plans (i : Fin m) :
        ∃ t : Strategy (sites i).C (sites i).Q (sites i).O, (sites i).succeeds t := by
      let p := sites i
      let _ : Fintype p.V := p.vertices
      apply guarded_search p.tree p.valid p.place p.side p.key p.live p.nonempty p.allows
      intro A sub many v cut
      obtain ⟨q,hq⟩ := p.probe A sub many v cut
      refine ⟨q,fun o => ?_⟩
      rcases hq o with h | ⟨w,hw,h⟩ | ⟨j,h | h⟩
      · exact .inl (card_le_one.mpr fun _ ha _ hb => h (mem_filter.mp ha) (mem_filter.mp hb))
      · exact .inr (.inl ⟨w,hw,fun c hc => h c (mem_filter.mp hc)⟩)
      · exact .inr (.inr ⟨j,.inl (fun c hc => h c (mem_filter.mp hc))⟩)
      · exact .inr (.inr ⟨j,.inr (fun c hc => h c (mem_filter.mp hc))⟩)
    exact Classical.axiomOfChoice plans
  · have hs : ∑ i, Nat.clog 2 (sites i).live.card ≤ (rounds+bill) * Nat.clog 2 (12*n) := by
      calc
        _ ≤ ∑ _i : Fin m, Nat.clog 2 (12*n) :=
          sum_le_sum fun i _ => Nat.clog_mono_right _ (sites i).size
        _ = m * Nat.clog 2 (12*n) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hm
    have hb := update_cost k [] rounds bill run
    simp only [List.map_nil, List.sum_nil, mul_zero, zero_add] at hb
    have hu : rounds + bill ≤ (3*k+4)*n := by nlinarith [Nat.mul_le_mul_left (3*(k+1)) hr]
    calc
      _ ≤ (k+1)*(rounds+bill) + (rounds+bill) + (rounds+bill) * Nat.clog 2 (12*n) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) hs
      _ = (k+2+Nat.clog 2 (12*n))*(rounds+bill) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hu

/-- `thm:lower` Capacity of padded answer transcripts. -/
theorem transcript_count_bound
    (objects outcomes calls : ℕ)
    (encode : Fin objects → (Fin calls → Fin outcomes))
    (hinj : Function.Injective encode) :
    objects ≤ transcriptCapacity outcomes calls := by
  exact BlobReconstructionProof.transcript_count_bound objects outcomes calls encode hinj

/-- `thm:lower` A bounded-depth strategy has a finite range. -/
theorem strategy_capacity {C O Q : Type*} [Fintype O] [Nonempty O]
    (t : Strategy C Q O) (s : ℕ) (h : t.within s) :
    ∃ out : Finset C, out.card ≤ (Fintype.card O)^s ∧
      ∀ o : Q → O, t.output o ∈ out := by
  exact BlobReconstructionProof.strategy_capacity t s h

/-- `thm:lower` An exact tree decoder needs exponentially many possible outputs. -/
theorem adaptive_lower {C O Q : Type*} [Fintype O] [Nonempty O]
    (t : Strategy C Q O) (s n : ℕ) (h : t.within s) (hn : 3 ≤ n)
    (objects : Finset C) (many : (2*n-5).doubleFactorial ≤ objects.card)
    (exactness : ∀ c ∈ objects, ∃ o : Q → O, t.output o = c) :
    ((n-3)/2)^((n-3)/2) ≤ (Fintype.card O)^s := by
  exact BlobReconstructionProof.adaptive_lower t s n h hn objects many exactness

/-- `lem:enumeration` Maximizing rank over a collection containing a full seed. -/
theorem maximum_triple_is_crucial {α : Type*} [DecidableEq α]
    (triples : Finset (Finset α)) (count : Finset α → ℕ) (full : ℕ)
    (crucial : Finset α → Prop) (seed : Finset α)
    (hseed : seed ∈ triples)
    (hmax : ∀ t ∈ triples, count t ≤ count seed)
    (hfull : ∃ t ∈ triples, count t = full)
    (hloss : ∀ t ∈ triples, ¬ crucial t → count t < full) :
    crucial seed := by
  exact BlobReconstructionProof.maximum_triple_is_crucial triples count full crucial seed hseed hmax hfull hloss

/-- `lem:enumeration` The new leaf must occur in a distinguishing query. -/
theorem distinguishing_query_uses_new_leaf {α β : Type*} [DecidableEq α]
    (old : Finset α) (newLeaf : α) (q : ℕ)
    (first second : Finset α → β)
    (hold : ∀ s ⊆ old, s.card = q → first s = second s)
    (hdist : ∃ s ⊆ insert newLeaf old, s.card = q ∧ first s ≠ second s) :
    ∃ s ⊆ insert newLeaf old, s.card = q ∧ newLeaf ∈ s ∧ first s ≠ second s := by
  exact BlobReconstructionProof.distinguishing_query_uses_new_leaf old newLeaf q first second hold hdist

/-- `lem:enumeration` A distinguishing filter keeps the truth and shrinks the set. -/
theorem elimination_preserves_truth {C O : Type*} [DecidableEq C] [DecidableEq O]
    (survivors : Finset C) (observe : C → O) (truth wrong : C)
    (htruth : truth ∈ survivors) (hwrong : wrong ∈ survivors)
    (hdist : observe wrong ≠ observe truth) :
    truth ∈ survivors.filter (fun c => observe c = observe truth) ∧
    (survivors.filter (fun c => observe c = observe truth)).card < survivors.card := by
  exact BlobReconstructionProof.elimination_preserves_truth survivors observe truth wrong htruth hwrong hdist

/-- `lem:enumeration` Adaptive elimination of distinguishable candidates. -/
theorem adaptive_query_tree {C Q O : Type*} (candidates : Finset C)
    (nonempty : candidates.Nonempty) (observe : C → Q → O)
    (equiv : C → C → Prop)
    (encodes : ∀ a ∈ candidates, ∀ b ∈ candidates,
      (∀ q, observe a q = observe b q) → equiv a b) :
    ∃ tree : Strategy C Q O, tree.within (candidates.card - 1) ∧
      ∀ c ∈ candidates, tree.output (observe c) ∈ candidates ∧
        equiv (tree.output (observe c)) c := by
  exact BlobReconstructionProof.adaptive_query_tree candidates nonempty observe equiv encodes

/-- `lem:enumeration` Local budgets for exhaustive seed search and elimination. -/
theorem piece_budget_bounds (d : ℕ) :
    pieceBudget 4 d ≤ 10 * (d + 1)^2 ∧
    pieceBudget 5 d ≤ 10 * (d + 1)^3 := by
  exact BlobReconstructionProof.piece_budget_bounds d

/-- `lem:enumeration` Power bounds aggregate over the tree of blobs. -/
theorem sum_of_degree_powers (degrees : List ℕ) (p : ℕ) (hp : p > 0) :
    (degrees.map (fun d => d^p)).sum ≤ (degrees.sum)^p := by
  exact BlobReconstructionProof.sum_of_degree_powers degrees p hp

end BlobReconstructionResults
