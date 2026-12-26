module

public import LongEdgeParsimony.Main

@[expose] public section

namespace LongEdgeParsimonyChallenge

open LongEdgeParsimony

theorem guarded_scores {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (hValid : ∀ x, WordOK (CoreWord L x)) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v), hValid (D v)⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D ∧
    Minimum (ICost T) T G = BinaryMinimum T D ∧
    ∀ A : V → Genome M, Fits T G A →
      (ICost T A = BinaryMinimum T D ∨ BCost T A = 2 * BinaryMinimum T D) →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) :=
  LongEdgeParsimonyProof.guarded_scores T D L hValid

theorem boundary_identity {V : Type*} [DecidableEq V] [Fintype V]
    (T : LongEdgeParsimony.BinaryTree V) (U : Finset V) :
    (Boundary T U).card + 2 * (U ∩ Leaves T).card = U.card + 2 * Components T U :=
  LongEdgeParsimonyProof.boundary_identity T U

theorem private_endpoint_bound {V : Type*} [DecidableEq V] [Fintype V] {M : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (E : Finset (Extremity M))
    (A : V → Genome M)
    (hPrivate : ∀ f : Adjacency M, (E ∩ f).Nonempty →
      (Support A f ∩ Leaves T).card ≤ 1) :
    Fintype.card V * E.card ≤ 2 *
      ∑ f ∈ (Finset.univ : Finset (Adjacency M)).filter (fun f => (E ∩ f).Nonempty),
        (Boundary T (Support A f)).card :=
  LongEdgeParsimonyProof.private_endpoint_bound T E A hPrivate

theorem padded_scores {V : Type*} [DecidableEq V] [Fintype V] {M b q : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (P : Padding M q) (step : V → ℕ) (hPrime : q.Prime) (hOdd : Odd q)
    (hStep : ∀ v ∈ Leaves T, 1 ≤ step v ∧ step v < q)
    (hInject : Set.InjOn step (↑(Leaves T) : Set V))
    (hValid : ∀ (x : Bits b) (v : V), WordOK (CoreWord L x ++ PadWord P (step v))) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v) ++ PadWord P (step v),
      hValid (D v) v⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D + ((Leaves T).card-1) * (q+1) ∧
    (∀ u ∈ Leaves T, ∀ v ∈ Leaves T, u ≠ v → q+1 ≤ BDistance (G u) (G v)) ∧
    ∀ A : V → Genome M, Fits T G A →
      BCost T A = Minimum (BCost T) T G →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) :=
  LongEdgeParsimonyProof.padded_scores T D L P step hPrime hOdd hStep hInject hValid

theorem forced_edges {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (hValid : ∀ x, WordOK (CoreWord L x)) (e : Sym2 V) (J : Finset (Fin b))
    (hEdge : e ∈ Edges T)
    (hSplit : ∀ i ∈ J, IsSplitEdge T (fun v => D v i) e)
    (hUnique : ∀ i ∈ J, ∀ f, IsSplitEdge T (fun v => D v i) f → f = e)
    (A : V → Genome M)
    (hFit : Fits T (fun v => ⟨CoreWord L (D v), hValid (D v)⟩) A) :
    (ICost T A = BinaryMinimum T D →
      J.card ≤ IDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2)) ∧
    (BCost T A = 2 * BinaryMinimum T D →
      2 * J.card ≤ BDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2)) :=
  LongEdgeParsimonyProof.forced_edges T D L hValid e J hEdge hSplit hUnique A hFit

theorem component_sum {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (w : Fin b → ℕ)
    (parts : Finset (Finset (Fin b))) (hParts : ComponentPartition D T parts)
    (hNonconstant : ∀ i a, ∃ v ∈ Leaves T, D v i = a)
    (hDistinct : ∀ i j, i ≠ j →
      (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j))
    (hPositive : ∀ i, 0 < w i) :
    SteinerMinimum D T w Finset.univ = ∑ K ∈ parts, SteinerMinimum D T w K :=
  LongEdgeParsimonyProof.component_sum T D w parts hParts hNonconstant hDistinct hPositive

theorem inversion_reachable {M : ℕ} (g h : Genome M) : ∃ d, InversionWalk g h d :=
  LongEdgeParsimonyProof.inversion_reachable g h

theorem adjacent_matching {M : ℕ} (g : Genome M) :
    (Adj g).card = M ∧ ∀ x : Extremity M, ((Adj g).filter fun f => x ∈ f).card = 1 :=
  LongEdgeParsimonyProof.adjacent_matching g

theorem breakpoint_eq {M : ℕ} (g h : Genome M) :
    BDistance g h = (Adj g \ Adj h).card :=
  LongEdgeParsimonyProof.breakpoint_eq g h

theorem breakpoint_le_inversion {M : ℕ} (g h : Genome M) :
    BDistance g h ≤ 2 * IDistance g h :=
  LongEdgeParsimonyProof.breakpoint_le_inversion g h

theorem guarded_distances {M b : ℕ} (L : Layout M b) (t : List (Signed M))
    (G : Bits b → Genome M) (hG : ∀ x, (G x).val = CoreWord L x ++ t) (x y : Bits b) :
    IDistance (G x) (G y) = (Finset.univ.filter fun i => x i ≠ y i).card ∧
    BDistance (G x) (G y) = 2 * (Finset.univ.filter fun i => x i ≠ y i).card :=
  LongEdgeParsimonyProof.guarded_distances L t G hG x y

theorem vertex_count {V : Type*} [DecidableEq V] [Fintype V]
    (T : LongEdgeParsimony.BinaryTree V) :
    Fintype.card V + 2 = 2 * (Leaves T).card :=
  LongEdgeParsimonyProof.vertex_count T

theorem pad_distances {M b q : ℕ} (L : Layout M b) (P : Padding M q)
    (ho : Odd q) (d k : ℕ) (hd : d < q) (hk : k < q)
    (G : Bits b → Genome M) (hG : ∀ x, (G x).val = CoreWord L x ++ PadWord P d)
    (x y : Bits b) (r : Genome M) (hr : r.val = CoreWord L y ++ PadWord P k) :
    BDistance (G x) r = 2 * (Finset.univ.filter fun i => x i ≠ y i).card + (if d = k then 0 else q+1) :=
  LongEdgeParsimonyProof.pad_distances L P ho d k hd hk G hG x y r hr

theorem odd_padded_scores {V : Type*} [DecidableEq V] [Fintype V] {M b q : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (P : Padding M q) (step : V → ℕ) (hOdd : Odd q)
    (hStep : ∀ v ∈ Leaves T, step v < q)
    (hInject : Set.InjOn step (↑(Leaves T) : Set V))
    (hValid : ∀ (x : Bits b) (v : V), WordOK (CoreWord L x ++ PadWord P (step v))) :
    let G : V → Genome M := fun v => ⟨CoreWord L (D v) ++ PadWord P (step v),
      hValid (D v) v⟩
    Minimum (BCost T) T G = 2 * BinaryMinimum T D + ((Leaves T).card-1) * (q+1) ∧
    (∀ u ∈ Leaves T, ∀ v ∈ Leaves T, u ≠ v → BDistance (G u) (G v) =
      2 * (Finset.univ.filter fun i => D u i ≠ D v i).card + (q+1)) ∧
    ∀ A : V → Genome M, Fits T G A →
      BCost T A = Minimum (BCost T) T G →
      ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i) :=
  LongEdgeParsimonyProof.odd_padded_scores T D L P step hOdd hStep hInject hValid

theorem unique_extension {V : Type*} [DecidableEq V] [Fintype V]
    (T : LongEdgeParsimony.BinaryTree V) (s A B : V → Bool)
    (ha : Fits T s A) (hb : Fits T s B)
    (ha' : BitsCost T A ≤ 1) (hb' : BitsCost T B ≤ 1) :
    A = B :=
  LongEdgeParsimonyProof.unique_extension T s A B ha hb ha' hb'

theorem eligible_minima {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) :
    ∃ A : V → Bits b, Fits T D A ∧
      (∀ i, BitsCost T (fun v => A v i) = Minimum (BitsCost T) T (fun v => D v i)) ∧
      ∀ v, Eligible D T Finset.univ (A v) :=
  LongEdgeParsimonyProof.eligible_minima T D

theorem eligible_path {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (hDistinct : ∀ i j, i ≠ j →
      (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j))
    (w : Fin b → ℕ) (x t : Bits b)
    (hx : Eligible D T Finset.univ x) (ht : Eligible D T Finset.univ t) :
    ∃ E : Finset (Bits b × Bits b),
      (∀ e ∈ E, CubeEdge Finset.univ e.1 e.2 ∧ Eligible D T Finset.univ e.1 ∧
        Eligible D T Finset.univ e.2) ∧
      Relation.ReflTransGen (fun a c => (a,c) ∈ E ∨ (c,a) ∈ E) x t ∧
      (∑ e ∈ E, CubeLength w e.1 e.2) ≤ CubeLength w x t :=
  LongEdgeParsimonyProof.eligible_path T D hDistinct w x t hx ht

theorem weighted_pruning {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b)
    (hDistinct : ∀ i j, i ≠ j →
      (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j))
    (w : Fin b → ℕ) :
    SteinerMinimum D T w Finset.univ ≤
      ∑ i, w i * Minimum (BitsCost T) T (fun v => D v i) :=
  LongEdgeParsimonyProof.weighted_pruning T D hDistinct w

theorem saturated_split {V : Type*} [DecidableEq V] [Fintype V] {M b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (L : Layout M b)
    (A : V → Genome M) (hA : ∀ v ∈ Leaves T, ∃ t, (A v).val = CoreWord L (D v) ++ t) (e : Sym2 V) (J : Finset (Fin b))
    (he : e ∈ Edges T) (hJ : ∀ i ∈ J, IsSplitEdge T (fun v => D v i) e)
    (hCost : ∀ i a c, (Boundary T (Support A (Feature L i a c))).card =
        Minimum (BitsCost T) T (fun v => D v i)) :
    J.card ≤ IDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2) ∧
    2 * J.card ≤ BDistance (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).1) (A (@Quotient.out (V × V) (Sym2.Rel.setoid V) e).2) :=
  LongEdgeParsimonyProof.saturated_split T D L A hA e J he hJ hCost

end LongEdgeParsimonyChallenge
