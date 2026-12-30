module
public import WernQuartets.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets

namespace Pass

abbrev Row := Fin 6 × Fin 6 × Fin 6 × Fin 6

def rows : List Row :=
  [(0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,3,4), (0,1,3,5), (0,1,4,5),
   (0,2,1,3), (0,2,1,4), (0,2,1,5), (0,2,3,4), (0,2,3,5), (0,2,4,5),
   (0,3,1,4), (0,3,1,5), (0,3,4,5), (0,4,1,5), (0,4,2,3), (0,5,2,3),
   (0,5,2,4), (0,5,3,4), (1,2,3,4), (1,2,3,5), (1,2,4,5), (1,3,4,5),
   (1,4,2,3), (1,5,2,3), (1,5,2,4), (1,5,3,4), (2,3,4,5)]

private def splitAt (f : Fin 6 → ℕ) (a b c d : Fin 6) : Prop :=
  max (f a) (f b) < min (f c) (f d) ∨ max (f c) (f d) < min (f a) (f b)

private lemma exact_rows (a b c d : Fin 6) :
    (a,b,c,d) ∈ rows ↔ a < b ∧ c < d ∧ a < c ∧ b ≠ c ∧ b ≠ d ∧
      ((splitAt geneticRank a b c d ∨ splitAt leftRank a b c d) ∨ splitAt rightRank a b c d) := by
  revert a b c d
  unfold splitAt
  decide +kernel

private def codes (q : Quartet 6) : Row := (q 0,q 1,q 2,q 3)

private lemma code_inj : Function.Injective codes := by
  intro q r h
  simp only [codes,Prod.mk.injEq] at h
  apply Function.Embedding.ext
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

def extend (r : Row) : FmQuartet :=
  fun i => ⟨(![r.1,r.2.1,r.2.2.1,r.2.2.2] i).val,by omega⟩

def input : List FmQuartet := rows.map extend

private lemma row_iff (r : Row) :
    (∃ q : Quartet 6, (canonical q ∧ q ∈ cycleSupport 6) ∧ codes q = r) ↔ r ∈ rows := by
  constructor
  · rintro ⟨q,⟨⟨ab,cd,ac⟩,hit⟩,rfl⟩
    exact (exact_rows _ _ _ _).mpr ⟨ab,cd,ac,q.injective.ne (by decide),
      q.injective.ne (by decide),hit⟩
  · rcases r with ⟨a,b,c,d⟩
    intro hr
    obtain ⟨ab,cd,ac,bc,bd,good⟩ := (exact_rows a b c d).mp hr
    have inj : Function.Injective (![a,b,c,d] : Fin 4 → Fin 6) := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals simp at eq
      all_goals omega
    exact ⟨⟨![a,b,c,d],inj⟩,⟨⟨ab,cd,ac⟩,good⟩,rfl⟩

lemma input_perm : qfmInputSix.Perm input := by
  classical
  let F := Finset.univ.filter fun q : Quartet 6 => canonical q ∧ q ∈ cycleSupport 6
  have eq : (F.toList.map codes).Perm rows := by
    apply (List.perm_ext_iff_of_nodup (F.nodup_toList.map code_inj) (by decide +kernel)).mpr
    intro r
    simpa only [F,List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
      using row_iff r
  have cast : extend ∘ codes = fun (q : Quartet 6) i => (⟨(q i).val,by omega⟩ : FmTaxon) := by
    funext q i
    fin_cases i <;> rfl
  have h := eq.map extend
  rw [List.map_map,cast] at h
  exact h

lemma child_perm {Q P : List FmQuartet} (h : Q.Perm P)
    (A : Finset FmTaxon) (x : FmTaxon) : (qfmChild Q A x).Perm (qfmChild P A x) := by
  unfold qfmChild
  exact (h.filter _).map _

local instance (A : Finset FmTaxon) (q : FmQuartet) : Decidable (satisfied A q) := by
  unfold satisfied twoTwo
  infer_instance

local instance (A : Finset FmTaxon) (q : FmQuartet) : Decidable (violated A q) := by
  unfold violated twoTwo
  infer_instance

def value (Q : List FmQuartet) (A : Finset FmTaxon) : ℤ × ℕ :=
  let s := (Q.filter (fun q => decide (satisfied A q))).length
  let v := (Q.filter (fun q => decide (violated A q))).length
  ((s : ℤ) - (v : ℤ),s)

lemma score_eq {Q P : List FmQuartet} (h : Q.Perm P) (A : Finset FmTaxon) :
    scores Q A = value P A := by
  have f {p q : FmQuartet → Bool} (same : ∀ x, p x = q x) :
      (Q.filter p).length = (P.filter q).length := by
    rw [funext same]
    exact (h.filter _).length_eq
  unfold scores value
  dsimp only
  have s := f (p := fun q => @decide (satisfied A q) (Classical.propDecidable _))
    (q := fun q => decide (satisfied A q)) (fun _ => decide_eq_decide.mpr Iff.rfl)
  have v := f (p := fun q => @decide (violated A q) (Classical.propDecidable _))
    (q := fun q => decide (violated A q)) (fun _ => decide_eq_decide.mpr Iff.rfl)
  rw [s,v]

local instance (X A L : Finset FmTaxon) (x : FmTaxon) : Decidable (eligible X A L x) := by
  unfold eligible
  infer_instance

local instance (x y : ℤ × ℕ) : Decidable (scoreLe x y) := by
  unfold scoreLe
  infer_instance

private def replay (X : Finset FmTaxon) (P : List FmQuartet) :
    Finset FmTaxon → Finset FmTaxon → List FmTaxon → Bool
  | A, L, [] => decide (∀ x, ¬ eligible X A L x)
  | A, L, x :: xs =>
    decide (eligible X A L x ∧
      ∀ y, eligible X A L y → scoreLe (value P (flip A y)) (value P (flip A x))) &&
      replay X P (flip A x) (insert x L) xs

private lemma replay_iff {Q P : List FmQuartet} (h : Q.Perm P)
    (X A L : Finset FmTaxon) (xs : List FmTaxon) :
    validPass X Q A L xs ↔ replay X P A L xs = true := by
  induction xs generalizing A L with
  | nil => simp only [validPass,replay,decide_eq_true_eq]
  | cons x xs ih =>
    simp only [validPass,replay,Bool.and_eq_true,decide_eq_true_eq,score_eq h,ih,and_assoc]

end Pass

open Pass in
theorem qfm_pass_witness :
    let X : Finset FmTaxon := {0,1,2,3,4,5}
    let Y : Finset FmTaxon := {0,1,2,3,6}
    let Q := qfmInputSix
    let R := qfmChild Q {0,1,2,3} 6
    let U := qfmChild R {0,1,6} 7
    validPass X Q {1,2} ∅ [0,3,1,4,2,5] ∧
    improvingPrefix Q {1,2} [0,3,1,4,2,5] 2 ∧
    validPass X Q {0,1,2,3} ∅ [1,0,4,5,2,3] ∧
    stationaryPass Q {0,1,2,3} [1,0,4,5,2,3] ∧
    validPass Y R {0,6} ∅ [1,0,3,6,2] ∧
    improvingPrefix R {0,6} [1,0,3,6,2] 1 ∧
    validPass Y R {0,1,6} ∅ [0,3,1,2,6] ∧
    stationaryPass R {0,1,6} [0,3,1,2,6] ∧
    validPass {0,1,6,7} U {0,1} ∅ [] := by
  dsimp only
  have child := child_perm input_perm {0,1,2,3} 6
  have last := child_perm child {0,1,6} 7
  simp only [replay_iff input_perm,replay_iff child,replay_iff last,
    improvingPrefix,stationaryPass,score_eq input_perm,score_eq child]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end WernQuartets
