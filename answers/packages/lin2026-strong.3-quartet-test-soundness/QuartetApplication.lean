import QuintetDensity
import SixRecognition

namespace QuartetSoundness.Cyclic
open Finset
set_option autoImplicit false

def fourOf {n : ℕ} (e : Fin 4 ↪o Fin n) : Four n :=
  ⟨e 0,e 1,e 2,e 3,e.strictMono (by decide),e.strictMono (by decide),e.strictMono (by decide)⟩
def fiveOf {n : ℕ} (e : Fin 5 ↪o Fin n) : Five n :=
  ⟨e 0,e 1,e 2,e 3,e 4,e.strictMono (by decide),e.strictMono (by decide),
    e.strictMono (by decide),e.strictMono (by decide)⟩

def deleteAt {k n : ℕ} (e : Fin (k+1) ↪o Fin n) (j : Fin (k+1)) : Fin k ↪o Fin n :=
  j.succAboveOrderEmb.trans e

def taxa {n k : ℕ} (e : Fin k ↪o Fin n) : Finset (Fin n) := univ.map e.toEmbedding
@[simp] theorem taxa_card {n k : ℕ} (e : Fin k ↪o Fin n) : (taxa e).card = k := by simp [taxa]
@[simp] theorem mem_taxa {n k : ℕ} (e : Fin k ↪o Fin n) (x : Fin n) :
    x ∈ taxa e ↔ ∃ j, e j=x := by simp [taxa]
@[simp] theorem taxa_order {n k : ℕ} (s : Finset (Fin n)) (h : s.card=k) :
    taxa (s.orderEmbOfFin h) = s := s.map_orderEmbOfFin_univ h
theorem taxa_inj {n k : ℕ} {e f : Fin k ↪o Fin n} (h : taxa e=taxa f) : e=f := by
  have he := Finset.orderEmbOfFin_unique' (taxa_card e) (f := e)
    (fun j => (mem_taxa _ _).mpr ⟨j,rfl⟩)
  have hf := Finset.orderEmbOfFin_unique' (taxa_card e) (f := f)
    (fun j => h ▸ (mem_taxa _ _).mpr ⟨j,rfl⟩)
  exact he.trans hf.symm

theorem taxa_omit {k n : ℕ} (e : Fin (k+1) ↪o Fin n) (a : Fin (k+1)) :
    taxa (deleteAt e a) = (taxa e).erase (e a) := by
  ext x
  rw [mem_taxa,mem_erase,mem_taxa]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨fun he => (Fin.succAbove_ne a i) (e.injective he),a.succAbove i,rfl⟩
  · rintro ⟨hne,j,rfl⟩
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (fun hj => hne (congrArg e hj))
    exact ⟨i, congrArg e hi⟩

theorem row_digit {n : ℕ} (Q : System n) (e : Fin 5 ↪o Fin n) (i : Fin 5) :
    digit (restriction Q (fiveOf e)) i = Q (fourOf (deleteAt e i)) := by
  fin_cases i <;> rfl

theorem rows_coherent {n : ℕ} (Q : System n) (e : Fin 6 ↪o Fin n) :
    Coherent (fun i => restriction Q (fiveOf (deleteAt e i))) := by
  intro i j hij
  rw [row_digit,row_digit]
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def badSet {n : ℕ} (Q : System n) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter (fun s => ∃ e : Fin 5 ↪o Fin n, taxa e=s ∧ restriction Q (fiveOf e) ∉ words)
noncomputable def errorSet {n : ℕ} (Q R : System n) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter (fun s => ∃ e : Fin 4 ↪o Fin n, taxa e=s ∧ Q (fourOf e) ≠ R (fourOf e))

theorem badSet_mem {n : ℕ} (Q : System n) (s : Finset (Fin n)) :
    s ∈ badSet Q ↔ ∃ e : Fin 5 ↪o Fin n, taxa e=s ∧ restriction Q (fiveOf e) ∉ words := by
  classical
  simp [badSet]
theorem errorSet_mem {n : ℕ} (Q R : System n) (s : Finset (Fin n)) :
    s ∈ errorSet Q R ↔ ∃ e : Fin 4 ↪o Fin n, taxa e=s ∧ Q (fourOf e) ≠ R (fourOf e) := by
  classical
  simp [errorSet]
theorem bad_uniform {n : ℕ} (Q : System n) : badSet Q ⊆ (univ : Finset (Fin n)).powersetCard 5 := by
  intro s hs
  obtain ⟨e,rfl,-⟩ := (badSet_mem Q _).mp hs
  exact mem_powersetCard.mpr ⟨subset_univ _,taxa_card _⟩
theorem error_uniform {n : ℕ} (Q R : System n) :
    errorSet Q R ⊆ (univ : Finset (Fin n)).powersetCard 4 := by
  intro s hs
  obtain ⟨e,rfl,-⟩ := (errorSet_mem Q R _).mp hs
  exact mem_powersetCard.mpr ⟨subset_univ _,taxa_card _⟩

theorem actual_propagation {n : ℕ} (Q : System n) : Propagates univ (badSet Q) := by
  intro Z hz x _ hx
  classical
  obtain ⟨e,rfl,hbad⟩ := (badSet_mem Q _).mp hz
  let S := insert x (taxa e)
  have hs : S.card = 6 := by simp [S, hx]
  let f := S.orderEmbOfFin hs
  have hf : taxa f=S := taxa_order _ _
  have hx' : x ∈ taxa f := hf ▸ mem_insert_self _ _
  obtain ⟨a,ha⟩ := (mem_taxa f _).mp hx'
  have hfa : deleteAt f a=e := taxa_inj (by rw [taxa_omit,ha,hf, show S.erase x = taxa e from erase_insert hx])
  by_contra! hn
  apply hbad
  rw [← hfa]
  apply sixth_word_forced (fun i => restriction Q (fiveOf (deleteAt f i))) a (rows_coherent Q f)
  intro j hja
  by_contra hj
  let W := taxa (deleteAt f j)
  have hw : W ∈ badSet Q := (badSet_mem Q _).mpr ⟨_,rfl,hj⟩
  have hwS : W = S.erase (f j) := (taxa_omit f j).trans (by rw [hf])
  have hxW : x ∈ W := by
    rw [hwS, mem_erase]
    exact ⟨fun hh => hja (f.injective (hh.symm.trans ha.symm)),mem_insert_self _ _⟩
  exact hn W hw hxW (hwS ▸ erase_subset _ _)

theorem error_hits {n : ℕ} (Q R : System n) (hR : TreeLike R) :
    ∀ Z ∈ badSet Q, ∃ Y ∈ errorSet Q R, Y ⊆ Z := by
  intro Z hz
  obtain ⟨e,rfl,hbad⟩ := (badSet_mem Q _).mp hz
  classical
  have hm : ∃ i : Fin 5, Q (fourOf (deleteAt e i)) ≠ R (fourOf (deleteAt e i)) := by
    by_contra! he
    have hw : restriction Q (fiveOf e) = restriction R (fiveOf e) := by
      rw [← pack_digit (restriction Q _), ← pack_digit (restriction R _)]
      exact congrArg pack (funext fun i => by simpa only [row_digit] using he i)
    exact hbad (hw ▸ hR (fiveOf e))
  obtain ⟨i,hi⟩ := hm
  exact ⟨taxa (deleteAt e i), (errorSet_mem Q R _).mpr ⟨_,rfl,hi⟩, taxa_omit e i ▸ erase_subset _ _⟩

theorem quartet_upper {n : ℕ} (Q R : System n) (hR : TreeLike R) :
    (badSet Q).card * n.choose 4 ≤ 5 * (errorSet Q R).card * n.choose 5 := by
  simpa using upper_density univ (errorSet Q R) (badSet Q) (error_uniform Q R)
    (bad_uniform Q) (error_hits Q R hR)

theorem quartet_lower {n : ℕ} (Q : System n) (k : ℕ) (h5 : 5 ≤ k) (hkn : k ≤ n)
    (sample_sound : 2*n.choose k ≤ 3*(badSamples univ (badSet Q) k).card) :
    10 * n.choose 5 ≤ 3 * k.choose 4 * (badSet Q).card := by
  simpa using soundness_bound (univ : Finset (Fin n)) (badSet Q) k h5 (by simpa)
    (bad_uniform Q) (actual_propagation Q) (by simpa using sample_sound)

theorem universal_minimum_bad {n : ℕ} (Q : System n) (bad : (badSet Q).Nonempty) :
    n-4 ≤ (badSet Q).card := by
  obtain ⟨Z,hZ⟩ := bad
  simpa using witnesses_in_sample (univ : Finset (Fin n)) univ (badSet Q)
    (bad_uniform Q) (actual_propagation Q) (subset_refl _) hZ (subset_univ _)

end QuartetSoundness.Cyclic
