module

public import SparseHomoplasy

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasyChallenge
open SparseHomoplasy Finset Relation

theorem clock_structure {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (fork : ∀ v ∉ N.samples, 2 ≤ (normalChildren N v).card) :
    Acyclic N ∧ HasNormalWitnesses N ∧
    (∀ v, ∃ tail, Path N N.root tail ∧ endpoint N.root tail = v) ∧
    (∀ a b z, (a, b) ∈ N.arcs →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) a z →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) z b → a = z ∨ z = b) := by
  exact Proof.clock_structure N t c fork

theorem literal_walk {m n : ℕ} (N : Network m n) (h : Fin n)
    (hh : 2 ≤ (parents N h).card) :
    ∃ x : Fin 4 → Fin n, x 1 = x 3 ∧ ∀ i,
      (x i, x (i+1)) ∈ N.arcs ∨
      (2 ≤ (parents N (x i)).card ∧ x (i-1) ≠ x (i+1) ∧
        (x (i-1), x i) ∈ N.arcs ∧ (x (i+1), x i) ∈ N.arcs) := by
  exact Proof.literal_walk N h hh

theorem reverse_repeats {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (d : ℕ) (hd : 0 < d) (x : ℕ → Fin n)
    (period : ∀ i, x (i + d) = x i)
    (walk : ∀ i, (x (i+1), x (i+2)) ∈ N.arcs ∨
      (2 ≤ (parents N (x (i+1))).card ∧ x i ≠ x (i+2) ∧
        (x i, x (i+1)) ∈ N.arcs ∧ (x (i+2), x (i+1)) ∈ N.arcs)) :
    3 ≤ d ∧ ∃ i, x i = x (i + 2) ∧ 2 ≤ (parents N (x i)).card := by
  exact Proof.reverse_repeats N t c d hd x period walk

theorem clean_ambiguity :
    ∃ (N M : Network 13 15) (t r : Fin 15 → ℕ) (H J : History 15 12),
      Clock N t ∧ Clock M r ∧
      (∀ v ∉ N.samples, 2 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 2 ≤ (normalChildren M v).card) ∧
      SampledSiblings N ∧ SampledSiblings M ∧
      (∀ i, Clean N H i ∧ Clean M J i ∧ Observation N H i = Observation M J i) ∧
      Witnesses N H univ 1 ∧ Witnesses M J univ 1 ∧
      ¬ (∃ f : Fin 15 ≃ Fin 15, ArcIso N M f) := by
  exact Proof.clean_ambiguity

theorem clean_pattern {m n : ℕ} (N : Network m n)
    (ac : Acyclic N) (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (short : ∀ a b d, (a, b) ∈ N.arcs →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) a d →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) d b → a = d ∨ d = b)
    (hn : HasNormalWitnesses N)
    (fork : ∀ x ∉ N.samples, ∃ a ∈ normalChildren N x, ∃ b, (x, b) ∈ N.arcs ∧ a ≠ b) :
    CleanPatternDetermines N := by
  exact Proof.clean_pattern N ac src short hn fork

theorem clean_sparse {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s)
    (g l : ℕ) (ac : Acyclic N) (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (cl : Clean N H i) : SparseAt N H i g l := by
  exact Proof.clean_sparse N H i g l ac src cl

theorem robust_merge {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (v w : Fin n) (a b : Fin s → Bool)
    (hv : v ∈ D.U) (hw : w ∈ D.U) (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, a i = H.bit i v ∧ b i = H.bit i w) :
    ((P.filter fun i => a i ≠ b i).card ≤ e ↔ v = w) := by
  exact Proof.robust_merge D P v w a b hv hw sub few agree

theorem robust_step {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (K : History n s)
    (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v) :
    (∀ x ∈ D.A, e < (PrivateSites K P D.A x).card →
      Terminal N D.U x ∧ PrivateSites K P D.A x ∩ D.S = OriginSites H D.S x) ∧
    ((∀ x ∈ D.A, (PrivateSites K P D.A x).card ≤ e) →
      ((∃ v ∈ D.U, v ≠ N.root) → ∃ x p q, Test K P D.A x p q e) ∧
      (∀ x p q, Test K P D.A x p q e → Terminal N D.U x ∧ parents N x = {p, q})) := by
  exact Proof.robust_step D P K sub few agree

theorem pair_unique {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (K : History n s)
    (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v)
    (none : ∀ x ∈ D.A, (PrivateSites K P D.A x).card ≤ e)
    (x p q : Fin n) (test : Test K P D.A x p q e) :
    ∀ y ∈ D.A, y ≠ x → e < (PairSites K P D.A x y).card → y = p ∨ y = q := by
  exact Proof.pair_unique D P K sub few agree none x p q test

theorem size_bound {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (b : Branching N) : n + 1 ≤ 2 * m := by
  exact Proof.size_bound N t c b

theorem clean_topology {m n k : ℕ} (N : Network m n) (M : Network m k)
    (t : Fin n → ℕ) (r : Fin k → ℕ) (c : Clock N t) (d : Clock M r)
    (b : Branching N) (b' : Branching M) : CleanIdentifies N M := by
  exact Proof.clean_topology N M t r c d b b'

theorem retained_witnesses {m n s : ℕ} (N : Network m n) (H : History n s)
    (S T : Finset (Fin s)) (e : ℕ) (w : Witnesses N H S (e + 1))
    (loss : (S \ T).card ≤ e) : Witnesses N H (S ∩ T) 1 := by
  exact Proof.retained_witnesses N H S T e w loss

theorem common_clean_topology {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (S T : Finset (Fin s)) (e : ℕ)
    (source : CleanIdentifies N M)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (fewH : (Finset.univ \ S).card ≤ e) (fewJ : (Finset.univ \ T).card ≤ e)
    (wH : Witnesses N H S (e + 1)) (wJ : Witnesses M J T (e + 1)) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f := by
  exact Proof.common_clean_topology N M H J S T e source same cleanH cleanJ fewH fewJ wH wJ

theorem frequent_clean_panel {m n s : ℕ} (N : Network m n) (H : History n s)
    (S R : Finset (Fin s)) (e : ℕ) (source : CleanPatternDetermines N)
    (clean : ∀ i ∈ S, Clean N H i) (few : (Finset.univ \ S).card ≤ e)
    (cover : ∀ i, Large (Observation N H) e i ↔
      ∃ j ∈ R, Observation N H i = Observation N H j)
    (w : Witnesses N H (LargeSites S (Observation N H) e) 1) :
    ∃ J : History n s, (∀ i ∈ R, Clean N J i ∧ Observation N H i = Observation N J i) ∧
      Witnesses N J R 1 := by
  exact Proof.frequent_clean_panel N H S R e source clean few cover w

theorem native_frequent {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (t : Fin n → ℕ) (r : Fin k → ℕ)
    (S T R : Finset (Fin s)) (e : ℕ) (c : Clock N t) (d : Clock M r)
    (bn : Branching N) (bm : Branching M)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (fewH : (univ \ S).card ≤ e) (fewJ : (univ \ T).card ≤ e)
    (cover : ∀ i, Large (Observation N H) e i ↔
      ∃ j ∈ R, Observation N H i = Observation N H j)
    (wH : Witnesses N H (LargeSites S (Observation N H) e) 1)
    (wJ : Witnesses M J (LargeSites T (Observation M J) e) 1) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f := by
  exact Proof.native_frequent N M H J t r S T R e c d bn bm same cleanH cleanJ fewH fewJ cover wH wJ

theorem normal_child_fan {m n : ℕ} (N : Network m n) (v : Fin n)
    (acyclic : Acyclic N) (normal : HasNormalWitnesses N) :
    ∃ paths : ↥(normalChildren N v) → List (Fin n), Fan N v paths := by
  exact Proof.normal_child_fan N v acyclic normal

theorem certified_states {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (sparse : SparseAt N H i g l) :
    (g + 1 < endpointOnes N H i v p → H.bit i v = true) ∧
    (l < (normalChildren N v).card - endpointOnes N H i v p → H.bit i v = false) := by
  exact Proof.certified_states N H i v g l p fan sparse

theorem full_fan_recovery {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (enough : g + l + 2 ≤ (normalChildren N v).card)
    (sparse : SparseAt N H i g l) :
    (H.bit i v = true ↔ g + 1 < endpointOnes N H i v p) := by
  exact Proof.full_fan_recovery N H i v g l p fan enough sparse

theorem same_realized {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (g l : ℕ) (f : Fin n ≃ Fin k)
    (iso : ArcIso N M f) (ac : Acyclic N) (hw : HasNormalWitnesses N)
    (degree : ∀ v ∉ N.samples, g + l + 2 ≤ (normalChildren N v).card)
    (same : ∀ i, Observation N H i = Observation M J i)
    (sp : ∀ i, SparseAt N H i g l) (sp' : ∀ i, SparseAt M J i g l) :
    ∀ i v, H.bit i v = J.bit i (f v) := by
  exact Proof.same_realized N M H J g l f iso ac hw degree same sp sp'

theorem native_recovery {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (t : Fin n → ℕ) (r : Fin k → ℕ)
    (S T : Finset (Fin s)) (e g l : ℕ) (pos : 1 ≤ g + l)
    (c : Clock N t) (d : Clock M r)
    (deg : ∀ v ∉ N.samples, g + l + 2 ≤ (normalChildren N v).card)
    (deg' : ∀ v ∉ M.samples, g + l + 2 ≤ (normalChildren M v).card)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (excH : ∀ i ∉ S, SparseAt N H i g l) (excJ : ∀ i ∉ T, SparseAt M J i g l)
    (fewH : (univ \ S).card ≤ e) (fewJ : (univ \ T).card ≤ e)
    (wH : Witnesses N H S (e + 1)) (wJ : Witnesses M J T (e + 1)) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f ∧ ∀ i v, H.bit i v = J.bit i (f v) := by
  exact Proof.native_recovery N M H J t r S T e g l pos c d deg deg' same cleanH cleanJ excH excJ fewH fewJ wH wJ

theorem tree_ambiguity (e : ℕ) (positive : 1 ≤ e) :
    ∃ N M : Network 6 7, (∃ t r, Clock N t ∧ Clock M r) ∧ ¬ (∃ f : Fin 7 ≃ Fin 7, ArcIso N M f) ∧
      (∀ v ∉ N.samples, 4 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 4 ≤ (normalChildren M v).card) ∧
      ∃ (s : ℕ) (H J : History 7 s) (S T : Finset (Fin s)),
        s = 7 * e ∧ 0 < s ∧
        (∀ i, Observation N H i = Observation M J i) ∧
        (∀ i ∈ S, Clean N H i) ∧ (∀ i ∈ T, Clean M J i) ∧
        (∀ i, SparseAt N H i 1 1 ∧ SparseAt M J i 1 1) ∧
        (Finset.univ \ S).card = e ∧ (Finset.univ \ T).card = e ∧
        Witnesses N H S e ∧ Witnesses M J T e := by
  exact Proof.tree_ambiguity e positive

theorem sharp_witness_topology (e : ℕ) (positive : 1 ≤ e) :
    ∃ N M : Network 6 7, ¬ (∃ f : Fin 7 ≃ Fin 7, ArcIso N M f) ∧
      (∀ v ∉ N.samples, 4 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 4 ≤ (normalChildren M v).card) ∧
      ∃ (s : ℕ) (H J : History 7 s) (S T : Finset (Fin s)),
        (∀ i, Observation N H i = Observation M J i) ∧
        (∀ i ∈ S, Clean N H i) ∧ (∀ i ∈ T, Clean M J i) ∧
        (∀ i, SparseAt N H i 1 1 ∧ SparseAt M J i 1 1) ∧
        (Finset.univ \ S).card = e ∧ (Finset.univ \ T).card = e ∧
        Witnesses N H S e ∧ Witnesses M J T e := by
  exact Proof.sharp_witness_topology e positive

theorem sharp_alignment {g l : ℕ} (pos : 1 ≤ g + l) (k : ℕ) :
    ∃ (N : Network (g + l + 2) (g + l + 3)) (v : Fin (g + l + 3)) (t : Fin (g + l + 3) → ℕ),
      Clock N t ∧ Branching N ∧ v ∉ N.samples ∧ (normalChildren N v).card = g + l + 1 ∧
      N.arcs = insert (N.root, v) ((N.samples.erase N.root).image (fun a => (v, a))) ∧
      ∃ (s : ℕ) (H J : History (g + l + 3) (s + 1)),
        (∀ i, Observation N H i = Observation N J i) ∧
        (∀ i ∈ univ.erase 0, Clean N H i ∧ Clean N J i ∧ H.bit i = J.bit i) ∧
        Witnesses N H (univ.erase 0) k ∧ Witnesses N J (univ.erase 0) k ∧
        SparseAt N H 0 g l ∧ SparseAt N J 0 g l ∧ H.bit 0 v = false ∧ J.bit 0 v = true := by
  exact Proof.sharp_alignment pos k

theorem sharp_fan {g l : ℕ} (pos : 1 ≤ g + l) :
    ∃ N : Network (g + l + 2) (g + l + 3), ∃ v : Fin (g + l + 3),
      v ∉ N.samples ∧ (normalChildren N v).card = g + l + 1 ∧
      N.arcs = insert (N.root, v)
        ((N.samples.erase N.root).image (fun a => (v, a))) ∧
      ∃ H J : History (g + l + 3) 1,
        SparseAt N H 0 g l ∧ SparseAt N J 0 g l ∧ Observation N H 0 = Observation N J 0 ∧
        H.bit 0 v = false ∧ J.bit 0 v = true := by
  exact Proof.sharp_fan pos

end SparseHomoplasyChallenge
