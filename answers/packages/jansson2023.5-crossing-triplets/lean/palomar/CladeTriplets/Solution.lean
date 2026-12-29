module
public import CladeTriplets.Results
public section
namespace CladeTripletsChallenge
open Finset
open scoped Classical BigOperators
open CladeTriplets

theorem same_dense {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) =
      ∑ U ∈ edges T, ∑ V ∈ edges S, strips T S w U V := by
  exact CladeTriplets.same_dense T S w

theorem opposite_sparse {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) = sparseOpp T S w := by
  exact CladeTriplets.opposite_sparse T S w

theorem same_sparse {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) = sparseSame T S w := by
  exact CladeTriplets.same_sparse T S w

theorem child_moments {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) (hc : crosses U V) :
    quantity w (U ∩ V) =
      (∑ H ∈ (children T U).filter (fun H => cover S H ⊆ V), quantity w H) +
      ∑ H ∈ (children T U).filter (fun H => crosses H V), quantity w (H ∩ V) := by
  exact CladeTriplets.child_moments T S w U V hu hv hc

theorem carried_or_path {n : ℕ} (T S : Tree n) (U V : Clade n)
    (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) :
    crosses U V ↔ V ⊂ cover S U ∧ ¬ cover T V ⊆ U ∧
      (V ∈ paths T S U ∨ ∃ H ∈ children T U, crosses H V) := by
  exact CladeTriplets.carried_or_path T S U V hu hv

theorem path_work {n : ℕ} (T S : Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + 2*S.nodes.card := by
  exact CladeTriplets.path_work T S

theorem sparse_distance {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      resolved T w + resolved S w - 2*sparseSame T S w - sparseOpp T S w := by
  exact CladeTriplets.sparse_distance T S w

theorem inversion_reduction (n : ℕ) (rank : ℕ → ℕ)
    (hbound : ∀ a < n, rank a < n)
    (hinj : Set.InjOn rank {a | a < n}) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank := by
  exact CladeTriplets.inversion_reduction n rank hbound hinj

theorem path_work_sharp {n : ℕ} (T S : Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + S.nodes.card :=
  CladeTriplets.path_work_sharp T S

theorem comb_exists (n : ℕ) (h : 0 < n) (r : ℕ → ℕ) :
    ∃ T : Tree n, T.nodes = combNodes n r :=
  CladeTriplets.comb_exists n h r

theorem comb_distance {n : ℕ} (T S : Tree n) (r : ℕ → ℕ)
    (t : T.nodes = combNodes n id) (s : S.nodes = combNodes n r) :
    tripleWeight T S (fun _ => 1) (fun i j => i ≠ j) = ↑(catDist n r) :=
  CladeTriplets.comb_distance T S r t s

theorem inversion_stable (n : ℕ) (rank : ℕ → ℕ) (hbound : ∀ a < n, rank a ≤ n) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank :=
  CladeTriplets.inversion_stable n rank hbound

theorem sweep_step {n : ℕ} (T : Tree n) (i : intervals T) (f : Bool) (c d l : Fin n)
    (adj : d.val = c.val + 1) (low : IsLeast (↑(leftEnd T f c d) : Set (Fin n)) l)
    (C : Clade n) (old : represents T f c C) :
    represents T f d (advance C c l) :=
  CladeTriplets.sweep_step T i f c d l adj low C old

theorem append_cut {n : ℕ} (w : Fin n → ℚ) (C : Clade n) (c d : Fin n)
    (adj : d.val = c.val + 1) :
    pairSum w (insert c C) d = pairSum w C c :=
  CladeTriplets.append_cut w C c d adj

theorem erase_gain {n : ℕ} (w : Fin n → ℚ) (C : Clade n) (j z : Fin n) (h : j ∈ C) :
    pairSum w (C.erase j) z = pairSum w C z + quantity w (blockL C j) * quantity w (blockR C j z) :=
  CladeTriplets.erase_gain w C j z h

theorem scan_exists {n : ℕ} (T : Tree n) (f : Bool) :
    ∃ C : Fin n → Clade n, scan T f C :=
  CladeTriplets.scan_exists T f

theorem scan_work {n : ℕ} (T : Tree n) (f : Bool) (C : Fin n → Clade n)
    (s : scan T f C) (z : Fin n) :
    (∑ k ∈ range z.val, removals C k) + (C z).card ≤ z.val :=
  CladeTriplets.scan_work T f C s z

theorem sweep_agree {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D E F : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : reverseScan T E) (s : reverseScan S F) :
    readout w C D + readout (w ∘ Fin.rev) E F =
      tripleWeight T S w (fun a b => a ≠ 0 ∧ a = b) :=
  CladeTriplets.sweep_agree T S w i j C D E F p q r.spec s.spec

theorem sweep_opp {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D G H : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : scan T false G) (s : scan S false H) :
    readout w C C - readout w C H + (readout w D D - readout w D G) =
      tripleWeight T S w (fun a b => a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) :=
  CladeTriplets.sweep_opp T S w i j C D G H p q r s

theorem sweep_distance {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D E F G H : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : reverseScan T E) (s : reverseScan S F)
    (g : scan T false G) (h : scan S false H) :
    tripleWeight T S w (fun a b => a ≠ b) =
      (readout w C C + readout (w ∘ Fin.rev) E E) +
      (readout w D D + readout (w ∘ Fin.rev) F F) -
      2*(readout w C D + readout (w ∘ Fin.rev) E F) -
      (readout w C C - readout w C H + (readout w D D - readout w D G)) :=
  CladeTriplets.sweep_distance T S w i j C D E F G H p q r.spec s.spec g h

theorem strip_arithmetic {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (u : U ∈ edges T) (v : V ∈ edges S) :
    let P := parent T U
    let Q := parent S V
    let m := fun A B => quantity w (A ∩ B)
    strips T S w U V = pairWeight w (U ∩ V) * (m P Q - m U Q - m P V + m U V) ∧
    opposite T S w U V = m U V * (m U Q - m U V) * (m P V - m U V) :=
  CladeTriplets.strip_arithmetic T S w U V u v

theorem reverse_scan_exists {n : ℕ} (T : Tree n) : ∃ C : Fin n → Clade n, reverseScan T C :=
  CladeTriplets.reverse_scan_exists T

end CladeTripletsChallenge
