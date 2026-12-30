module

public import CladeTriplets

@[expose] public section

namespace CladeTripletsChallenge
open CladeTriplets
open Finset
open scoped Classical BigOperators

theorem same_dense {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) =
      ∑ U ∈ edges T, ∑ V ∈ edges S, strips T S w U V := by
  exact CladeTriplets.same_dense T S w

theorem opp_dense {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) =
      ∑ U ∈ edges T, ∑ V ∈ edges S, opposite T S w U V := by
  exact CladeTriplets.opp_dense T S w

theorem resolved_mass {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i _ => i ≠ 0) = resolved T w := by
  exact CladeTriplets.resolved_mass T S w

theorem strip_arithmetic {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (u : U ∈ edges T) (v : V ∈ edges S) :
    let P := parent T U
    let Q := parent S V
    let m := fun A B => quantity w (A ∩ B)
    strips T S w U V = pairWeight w (U ∩ V) * (m P Q - m U Q - m P V + m U V) ∧
    opposite T S w U V = m U V * (m U Q - m U V) * (m P V - m U V) := by
  exact CladeTriplets.strip_arithmetic T S w U V u v

theorem opposite_sparse {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) = sparseOpp T S w := by
  exact CladeTriplets.opposite_sparse T S w

theorem same_sparse {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) = sparseSame T S w := by
  exact CladeTriplets.same_sparse T S w

theorem child_moments {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) (hc : crosses U V) :
    quantity w (U ∩ V) =
      (∑ H ∈ (children T U).filter (fun H => cover S H ⊆ V), quantity w H) +
      ∑ H ∈ (children T U).filter (fun H => crosses H V), quantity w (H ∩ V) := by
  exact CladeTriplets.child_moments T S w U V hu hv hc

theorem carried_or_path {n : ℕ} (T S : CladeTriplets.Tree n) (U V : Clade n)
    (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) :
    crosses U V ↔ V ⊂ cover S U ∧ ¬ cover T V ⊆ U ∧
      (V ∈ paths T S U ∨ ∃ H ∈ children T U, crosses H V) := by
  exact CladeTriplets.carried_or_path T S U V hu hv

theorem path_work_sharp {n : ℕ} (T S : CladeTriplets.Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + S.nodes.card := by
  exact CladeTriplets.path_work_sharp T S

theorem path_work {n : ℕ} (T S : CladeTriplets.Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + 2*S.nodes.card := by
  exact CladeTriplets.path_work T S

theorem sparse_distance {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      resolved T w + resolved S w - 2*sparseSame T S w - sparseOpp T S w := by
  exact CladeTriplets.sparse_distance T S w

theorem comb_exists (n : ℕ) (h : 0 < n) (r : ℕ → ℕ) :
    ∃ T : CladeTriplets.Tree n, T.nodes = combNodes n r := by
  exact CladeTriplets.comb_exists n h r

theorem comb_distance {n : ℕ} (T S : CladeTriplets.Tree n) (r : ℕ → ℕ)
    (t : T.nodes = combNodes n id) (s : S.nodes = combNodes n r) :
    tripleWeight T S (fun _ => 1) (fun i j => i ≠ j) = ↑(catDist n r) := by
  exact CladeTriplets.comb_distance T S r t s

theorem inversion_stable (n : ℕ) (rank : ℕ → ℕ) (hbound : ∀ a < n, rank a ≤ n) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank := by
  exact CladeTriplets.inversion_stable n rank hbound

theorem inversion_reduction (n : ℕ) (rank : ℕ → ℕ)
    (hbound : ∀ a < n, rank a < n)
    (hinj : Set.InjOn rank {a | a < n}) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank := by
  exact CladeTriplets.inversion_reduction n rank hbound hinj

theorem sweep_step {n : ℕ} (T : CladeTriplets.Tree n) (i : intervals T) (f : Bool) (c d l : Fin n)
    (adj : d.val = c.val + 1) (low : IsLeast (↑(leftEnd T f c d) : Set (Fin n)) l)
    (C : Clade n) (old : represents T f c C) :
    represents T f d (advance C c l) := by
  exact CladeTriplets.sweep_step T i f c d l adj low C old

theorem scan_exists {n : ℕ} (T : CladeTriplets.Tree n) (f : Bool) :
    ∃ C : Fin n → Clade n, scan T f C := by
  exact CladeTriplets.scan_exists T f

theorem append_cut {n : ℕ} (w : Fin n → ℚ) (C : Clade n) (c d : Fin n)
    (adj : d.val = c.val + 1) :
    pairSum w (insert c C) d = pairSum w C c := by
  exact CladeTriplets.append_cut w C c d adj

theorem erase_gain {n : ℕ} (w : Fin n → ℚ) (C : Clade n) (j z : Fin n) (h : j ∈ C) :
    pairSum w (C.erase j) z = pairSum w C z + quantity w (blockL C j) * quantity w (blockR C j z) := by
  exact CladeTriplets.erase_gain w C j z h

theorem scan_work {n : ℕ} (T : CladeTriplets.Tree n) (f : Bool) (C : Fin n → Clade n)
    (s : scan T f C) (z : Fin n) :
    (∑ k ∈ range z.val, removals C k) + (C z).card ≤ z.val := by
  exact CladeTriplets.scan_work T f C s z

theorem scan_count {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (f g : Bool) (C D : Fin n → Clade n)
    (p : scan T f C) (q : scan S g D) :
    readout w C D = tripleWeight T S w (fun a b => accepts f a ∧ accepts g b) := by
  exact CladeTriplets.scan_count T S w i j f g C D p q

theorem reverse_scan_exists {n : ℕ} (T : CladeTriplets.Tree n) :
    ∃ C : Fin n → Clade n, reverseScan T C := by
  exact CladeTriplets.reverse_scan_exists T

theorem sweep_agree {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D E F : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : reverseScan T E) (s : reverseScan S F) :
    readout w C D + readout (w ∘ Fin.rev) E F =
      tripleWeight T S w (fun a b => a ≠ 0 ∧ a = b) := by
  exact CladeTriplets.sweep_agree T S w i j C D E F p q r.spec s.spec

theorem sweep_opp {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D G H : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : scan T false G) (s : scan S false H) :
    readout w C C - readout w C H + (readout w D D - readout w D G) =
      tripleWeight T S w (fun a b => a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) := by
  exact CladeTriplets.sweep_opp T S w i j C D G H p q r s

theorem sweep_distance {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D E F G H : Fin n → Clade n)
    (p : scan T true C) (q : scan S true D)
    (r : reverseScan T E) (s : reverseScan S F)
    (g : scan T false G) (h : scan S false H) :
    tripleWeight T S w (fun a b => a ≠ b) =
      (readout w C C + readout (w ∘ Fin.rev) E E) +
      (readout w D D + readout (w ∘ Fin.rev) F F) -
      2*(readout w C D + readout (w ∘ Fin.rev) E F) -
      (readout w C C - readout w C H + (readout w D D - readout w D G)) := by
  exact CladeTriplets.sweep_distance T S w i j C D E F G H p q r.spec s.spec g h

theorem third_formula {n : ℕ} (w : Fin n → ℚ) (I : Clade n) :
    orderedMass w (fun x y z => x ∈ I ∧ y ∈ I ∧ z ∈ I) = 6 * thirdWeight w I := by
  exact CladeTriplets.third_formula w I

theorem repeat_formula {n : ℕ} (w : Fin n → ℚ) (I A : Clade n) (ha : A ⊆ I) :
    orderedMass w (fun x y z => (x ∈ I ∧ y ∈ I ∧ z ∈ I) ∧ major A x y z) =
      6 * repeatMass w I A := by
  exact CladeTriplets.repeat_formula w I A ha

theorem joint_formula {n : ℕ} (w : Fin n → ℚ) (I A B : Clade n) (ha : A ⊆ I) (hb : B ⊆ I) :
    orderedMass w (fun x y z => (x ∈ I ∧ y ∈ I ∧ z ∈ I) ∧ major A x y z ∧ major B x y z) =
      6 * jointMass w I A B := by
  exact CladeTriplets.joint_formula w I A B ha hb

theorem total_mass {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun _ _ => True) = thirdWeight w univ := by
  exact CladeTriplets.total_mass T S w

theorem cell_formula {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) (P Q : Clade n) :
    orderedMass w (fun x y z => fanAt T P x y z ∧ fanAt S Q x y z) =
      6 * fanCell T S w P Q := by
  exact CladeTriplets.cell_formula T S w P Q

theorem unique_fan_cell {n : ℕ} (T : CladeTriplets.Tree n) (P : Clade n) (p : P ∈ inner T)
    (x y z : Fin n) (d : x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    fanAt T P x y z ↔ shape T x y z = 0 ∧ cover T {x,y,z} = P := by
  exact CladeTriplets.unique_fan_cell T P p x y z d

theorem fan_dense {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i = 0 ∧ j = 0) =
      ∑ P ∈ inner T, ∑ Q ∈ inner S, fanCell T S w P Q := by
  exact CladeTriplets.fan_dense T S w

theorem fan_omission {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) (P Q : Clade n)
    (p : P ∈ inner T) (q : Q ∈ inner S) (h : ¬needed T S P Q) :
    fanCell T S w P Q = 0 := by
  exact CladeTriplets.fan_omission T S w P Q p q h

theorem same_omission {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) (P Q : Clade n)
    (p : P ∈ inner T) (q : Q ∈ inner S) (h : ¬needed T S P Q) :
    sameCell T S w P Q = 0 := by
  exact CladeTriplets.same_omission T S w P Q p q h

theorem fan_batch {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i = 0 ∧ j = 0) = batch T S (fanCell T S w) := by
  exact CladeTriplets.fan_batch T S w

theorem same_batch {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) = batch T S (sameCell T S w) := by
  exact CladeTriplets.same_batch T S w

theorem fan_distance {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      thirdWeight w univ - tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) -
      tripleWeight T S w (fun i j => i = 0 ∧ j = 0) := by
  exact CladeTriplets.fan_distance T S w

theorem batch_distance {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      thirdWeight w univ - batch T S (sameCell T S w) - batch T S (fanCell T S w) := by
  exact CladeTriplets.batch_distance T S w

theorem slot_total {n : ℕ} (T : CladeTriplets.Tree n) : sizeSum T = (inner T).card + (edges T).card := by
  exact CladeTriplets.slot_total T

theorem batch_work {n : ℕ} (T S : CladeTriplets.Tree n) :
    batchWork T S ≤ branchSum T * sizeSum S + sizeSum T * branchSum S + 4*n := by
  exact CladeTriplets.batch_work T S

theorem rank_prefix {n : ℕ} (r : Fin n → ℕ) (h : Monotone r) (i : Fin n) (t : ℕ) :
    r i < t ↔ i.val < threshold r t := by
  exact CladeTriplets.rank_prefix r h i t

theorem rectangle_prefix {n : ℕ} (w : Fin n → ℚ) (r s : Fin n → ℕ)
    (hr : Monotone r) (hs : Monotone s) (a b c d : ℕ) :
    let l := max (threshold r a) (threshold s c)
    let u := min (threshold r b) (threshold s d)
    (∑ i, if a ≤ r i ∧ r i < b ∧ c ≤ s i ∧ s i < d then w i else 0) =
      initial w (max l u) - initial w l := by
  exact CladeTriplets.rectangle_prefix w r s hr hs a b c d

theorem profile_counts {n : ℕ} (T S : CladeTriplets.Tree n) (w : Fin n → ℚ) :
    let A := tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j)
    let B := tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)
    let C := tripleWeight T S w (fun i j => i ≠ 0 ∧ j = 0)
    let D := tripleWeight T S w (fun i j => i = 0 ∧ j ≠ 0)
    let F := tripleWeight T S w (fun i j => i = 0 ∧ j = 0)
    C = resolved T w - A - B ∧ D = resolved S w - A - B ∧
      B = resolved T w + resolved S w - A - thirdWeight w univ + F := by
  exact CladeTriplets.profile_counts T S w

end CladeTripletsChallenge
