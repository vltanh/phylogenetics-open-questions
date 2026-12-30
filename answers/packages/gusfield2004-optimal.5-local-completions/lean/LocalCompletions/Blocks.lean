module

public import LocalCompletions.Retractions

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable {B : Type*}

def piece (X : Complete R C) (block : C → B) (b : B) :
    Complete R {i : C // block i = b} := pull X id Subtype.val

def Respects (X : Complete R C) (block : C → B) : Prop :=
  ∀ i j, Conflict X i j → block i = block j

theorem same_block {X : Complete R C} {block : C → B} (h : Respects X block)
    {i j : C} (l : Linked X i j) : block i = block j := by
  induction l with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h _ _ e)

theorem local_link {X : Complete R C} {block : C → B} (h : Respects X block)
    {b : B} {i j : C} (hi : block i = b) (l : Linked X i j) :
    Linked (piece X block b) ⟨i,hi⟩ ⟨j,(same_block h l).symm.trans hi⟩ := by
  induction l with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail e

theorem local_active {X : Complete R C} {block : C → B} (h : Respects X block)
    {b : B} {i : C} (hi : block i = b) (ac : NontrivialAt X i) :
    NontrivialAt (piece X block b) ⟨i,hi⟩ := by
  obtain ⟨j, hj⟩ := ac
  exact ⟨⟨j, (h i j hj).symm.trans hi⟩, hj⟩

theorem unfold_glue (block : C → B)
    (A : ∀ b : B, Complete R {i : C // block i = b}) (b : B) :
    piece (glued block A) block b = A b := by
  funext r i
  obtain ⟨i, rfl⟩ := i
  rfl

theorem assemble {U : Partial R C} {block : C → B}
    {A : ∀ b : B, Complete R {i : C // block i = b}}
    (h : ∀ b, Completes (blockProjection U block b) (A b)) :
    Completes U (glued block A) :=
  fun r i => h (block i) r ⟨i,rfl⟩

variable [LinearOrder C]

theorem check_blocks {X : Complete R C} {block : C → B} (h : Respects X block) :
    SongGood X ↔ ∀ b, SongGood (piece X block b) := by
  constructor
  · exact fun hs _ => pull_good hs _ _ (fun _ _ hyp => hyp)
  intro A c hc
  have loc := A (block c) ⟨c,rfl⟩ (local_active h rfl hc)
  obtain ⟨Q, hQ, hw⟩ := loc.2
  refine ⟨?_, Q, hQ, ?_⟩
  · intro i j u v li lu ij uv e d
    exact loc.1 _ ⟨j, (same_block h (li.tail e)).symm⟩ _
      ⟨v, (same_block h (lu.tail d)).symm⟩ (local_link h rfl li)
      (local_link h rfl lu) ij uv e d
  · intro i j li ij e
    exact hw _ ⟨j, (same_block h (li.tail e)).symm⟩ (local_link h rfl li) ij e

theorem feasible_by_blocks {B : Type*} (U : Partial R C) (block : C → B)
    (hblock : ∀ i j, PossibleConflict U i j → block i = block j) :
    Satisfiable U ↔ ∀ b, Satisfiable (blockProjection U block b) := by
  constructor
  · rintro ⟨X, x, hx⟩ b
    exact ⟨piece X block b, fun r i => x r i.val,
      (check_blocks (X := X) (block := block) (fun i j e => hblock _ _ ⟨X,x,e⟩)).mp hx b⟩
  · intro H
    choose A ca ha using H
    have h := assemble ca
    refine ⟨_, h, (check_blocks (block := block) (fun i j e => hblock _ _ ⟨_,h,e⟩)).mpr ?_⟩
    intro b
    rw [unfold_glue]
    exact ha b

theorem local_first {X : Complete R C} {block : C → B} (h : Respects X block)
    {b : B} {i : C} (hi : block i = b) :
    First (piece X block b) ⟨i, hi⟩ ↔ First X i := by
  constructor
  · rintro ⟨ha, hm⟩
    exact ⟨image_active ha, fun j l => hm _ (local_link h hi l)⟩
  · rintro ⟨ha, hm⟩
    exact ⟨local_active h hi ha, fun j l => hm _ (image_link l)⟩

variable [Fintype C] [Fintype B] [DecidableEq B]

theorem sum_blocks {X : Complete R C} {block : C → B} (h : Respects X block) :
    gallCount X = ∑ b, gallCount (piece X block b) := by
  classical
  let E : {i // First X i} ≃ Σ b, {j // First (piece X block b) j} :=
    { toFun := fun i => ⟨block i.val, ⟨⟨i.val,rfl⟩, (local_first h rfl).mpr i.property⟩⟩
      invFun := fun p => ⟨p.2.val.val, (local_first h p.2.val.property).mp p.2.property⟩
      left_inv := fun i => rfl
      right_inv := by
        rintro ⟨b, ⟨⟨i, hi⟩, _⟩⟩
        subst b
        rfl }
  rw [first_card, Fintype.card_congr E, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ => (first_card _).symm

theorem optimum_by_blocks
    (U : Partial R C) (block : C → B)
    (hblock : ∀ i j, PossibleConflict U i j → block i = block j)
    («local» : ∀ b : B, Complete R {i : C // block i = b})
    (hlocal : ∀ b, Optimal (blockProjection U block b) («local» b)) :
    Optimal U (glued block «local») ∧
      gallCount (glued block «local») = ∑ b, gallCount («local» b) := by
  have h := assemble (fun b => (hlocal b).1)
  have hr : Respects (glued block «local») block := fun i j e => hblock _ _ ⟨_, h, e⟩
  have hs : SongGood (glued block «local») := by
    apply (check_blocks hr).mpr
    intro b
    rw [unfold_glue]
    exact (hlocal b).2.1
  have eq := sum_blocks hr
  simp only [unfold_glue] at eq
  refine ⟨⟨h,hs,?_⟩, eq⟩
  intro Y cy sy
  have hy : Respects Y block := fun i j e => hblock _ _ ⟨Y,cy,e⟩
  rw [eq, sum_blocks hy]
  exact Finset.sum_le_sum fun b _ =>
    (hlocal b).2.2 _ (fun r i => cy r i.val) ((check_blocks hy).mp sy b)

end LocalCompletions
