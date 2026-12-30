module

public import NelpRecognition.Vocabulary
public import NelpRecognition.Selection
public import NelpRecognition.Bounds

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open NelpRecognition.Metric Finset
open scoped Classical

variable {n m : ℕ}
variable {N : Network n m} {S : Finset (FullTreeCode m)} {x : Fin m}
variable {u v : Vert n} {p q : Metric.WeightedPath n}

private theorem restrict_path (s : Step n → Bool) :
    follows (withOptions N s) u v p ↔
    follows N.graph u v p ∧ ∀ e ∈ p, s e = true := by
  induction p generalizing u with
  | nil => simp [follows]
  | cons e p ih =>
    obtain ⟨a,w,b⟩ := e
    rw [follows, follows, ih]
    simp only [withOptions, mem_filter, List.forall_mem_cons]
    tauto

theorem embedding_table (N : Network n m) (s : Step n → Bool) (D : FullTreeCode m) :
    produces (templates N) s D ↔ restrictedImage N s D := by
  constructor
  · rintro ⟨p,⟨f,h,eq⟩,used⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨f,fun x => (restrict_path s).mpr ⟨h.1 x,?_⟩,h.2,rfl⟩
    intro e he
    exact used e (mem_biUnion.mpr ⟨x,mem_univ _,List.mem_toFinset.mpr he⟩)
  · rintro ⟨f,h,c,rfl⟩
    have h' (x) := (restrict_path s).mp (h x)
    refine ⟨footprint f,⟨f,⟨fun x => (h' x).1,c⟩,rfl⟩,?_⟩
    intro a ha
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp ha
    exact (h' x).2 a (List.mem_toFinset.mp hx)

theorem host_test (N : Network n m) (S : Finset (FullTreeCode m)) (xs : List (Step n)) :
    holds (project xs (requirements (templates N) S)) (fun _ => false) ↔
    ∃ s : Step n → Bool, outside xs (fun _ => false) s ∧
      ∀ D, restrictedImage N s D ↔ D ∈ S := by
  simp only [project_iff,requirements_iff,exactImage,embedding_table]

theorem host_choice (N : Network n m) (S : Finset (FullTreeCode m)) (xs : List (Step n))
    (unique : xs.Nodup)
    (h : holds (project xs (requirements (templates N) S)) (fun _ => false)) :
    let r := representative (templates N) S xs
    outside xs (fun _ => false) r ∧ (∀ D, restrictedImage N r D ↔ D ∈ S) ∧
    ∀ t : Step n → Bool, outside xs (fun _ => false) t →
      (∀ D, restrictedImage N t D ↔ D ∈ S) → before r t xs := by
  obtain ⟨off,ok,first⟩ := recover_correct _ _ unique _ h
  simp only [requirements_iff,exactImage,embedding_table] at ok first
  exact ⟨off,ok,first⟩

end NelpRecognition
