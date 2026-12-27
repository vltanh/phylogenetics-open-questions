module

public import SparseHomoplasy.Cycle
public import SparseHomoplasy.Time
public import SparseHomoplasy.Procedure
public import SparseHomoplasy.Sharp

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy

theorem retained_witnesses {m n s : ℕ} (N : Network m n) (H : History n s)
    (S T : Finset (Fin s)) (e : ℕ) (w : Witnesses N H S (e + 1))
    (loss : (S \ T).card ≤ e) : Witnesses N H (S ∩ T) 1 :=
  Proof.retained_witnesses N H S T e w loss

theorem common_clean_topology {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (S T : Finset (Fin s)) (e : ℕ)
    (source : CleanIdentifies N M)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (fewH : (Finset.univ \ S).card ≤ e) (fewJ : (Finset.univ \ T).card ≤ e)
    (wH : Witnesses N H S (e + 1)) (wJ : Witnesses M J T (e + 1)) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f :=
  Proof.common_clean_topology N M H J S T e source same cleanH cleanJ fewH fewJ wH wJ

theorem frequent_clean_panel {m n s : ℕ} (N : Network m n) (H : History n s)
    (S R : Finset (Fin s)) (e : ℕ) (source : CleanPatternDetermines N)
    (clean : ∀ i ∈ S, Clean N H i) (few : (Finset.univ \ S).card ≤ e)
    (cover : ∀ i, Large (Observation N H) e i ↔
      ∃ j ∈ R, Observation N H i = Observation N H j)
    (w : Witnesses N H (LargeSites S (Observation N H) e) 1) :
    ∃ J : History n s, (∀ i ∈ R, Clean N J i ∧ Observation N H i = Observation N J i) ∧
      Witnesses N J R 1 :=
  Proof.frequent_clean_panel N H S R e source clean few cover w

theorem normal_child_fan {m n : ℕ} (N : Network m n) (v : Fin n)
    (acyclic : Acyclic N) (normal : HasNormalWitnesses N) :
    ∃ paths : ↥(normalChildren N v) → List (Fin n), Fan N v paths :=
  Proof.normal_child_fan N v acyclic normal

theorem certified_states {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (sparse : SparseAt N H i g l) :
    (g + 1 < endpointOnes N H i v p → H.bit i v = true) ∧
    (l < (normalChildren N v).card - endpointOnes N H i v p → H.bit i v = false) :=
  Proof.certified_states N H i v g l p fan sparse

theorem full_fan_recovery {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (enough : g + l + 2 ≤ (normalChildren N v).card)
    (sparse : SparseAt N H i g l) :
    (H.bit i v = true ↔ g + 1 < endpointOnes N H i v p) :=
  Proof.full_fan_recovery N H i v g l p fan enough sparse

theorem sharp_fan {g l : ℕ} (pos : 1 ≤ g + l) :
    ∃ N : Network (g + l + 2) (g + l + 3), ∃ v : Fin (g + l + 3),
      v ∉ N.samples ∧ (normalChildren N v).card = g + l + 1 ∧
      N.arcs = insert (N.root, v)
        ((N.samples.erase N.root).image (fun a => (v, a))) ∧
      ∃ H J : History (g + l + 3) 1,
        SparseAt N H 0 g l ∧ SparseAt N J 0 g l ∧ Observation N H 0 = Observation N J 0 ∧
        H.bit 0 v = false ∧ J.bit 0 v = true :=
  Proof.sharp_fan pos

theorem sharp_witness_topology (e : ℕ) (positive : 1 ≤ e) :
    ∃ N M : Network 6 7, ¬ (∃ f : Fin 7 ≃ Fin 7, ArcIso N M f) ∧
      (∀ v ∉ N.samples, 4 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 4 ≤ (normalChildren M v).card) ∧
      ∃ (s : ℕ) (H J : History 7 s) (S T : Finset (Fin s)),
        (∀ i, Observation N H i = Observation M J i) ∧
        (∀ i ∈ S, Clean N H i) ∧ (∀ i ∈ T, Clean M J i) ∧
        (∀ i, SparseAt N H i 1 1 ∧ SparseAt M J i 1 1) ∧
        (Finset.univ \ S).card = e ∧ (Finset.univ \ T).card = e ∧
        Witnesses N H S e ∧ Witnesses M J T e :=
  Proof.sharp_witness_topology e positive

end SparseHomoplasy
