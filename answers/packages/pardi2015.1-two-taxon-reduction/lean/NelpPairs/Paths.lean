import NelpPairs.Defs

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

@[simp] lemma nilPath : follows G u v [] ↔ u = v := by rw [follows]

@[simp] lemma consPath {a b : Vert n} {l : ℝ} :
    follows G u v ((a,l,b)::p) ↔ u = a ∧ l ∈ G.weights a b ∧ follows G b v p := by
  rw [follows]

lemma appendPath (hp : follows G u v p) (hq : follows G v w q) :
    follows G u w (p ++ q) := by
  induction p generalizing u with
  | nil => simpa [nilPath.mp hp]
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨h,e,t⟩ := consPath.mp hp
    exact consPath.mpr ⟨h,e,ih t⟩

lemma splitPath (hp : follows G u v (p ++ q)) :
    ∃ a, follows G u a p ∧ follows G a v q := by
  induction p generalizing u with
  | nil => exact ⟨u, by simp, hp⟩
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨h,e,t⟩ := consPath.mp hp
    obtain ⟨c,x,y⟩ := ih t
    exact ⟨c,consPath.mpr ⟨h,e,x⟩,y⟩

@[simp] lemma lengthAppend (p q : WeightedPath n) :
    pathLength (p ++ q) = pathLength p + pathLength q := by simp [pathLength]

@[simp] lemma lengthNil : pathLength ([] : WeightedPath n) = 0 := by simp [pathLength]

@[simp] lemma lengthCons (e : Step n) (p : WeightedPath n) :
    pathLength (e::p) = e.2.1 + pathLength p := by simp [pathLength]

lemma reach (hp : follows G u v p) (ne : p ≠ []) : TransGen (arc G) u v := by
  induction p generalizing u with
  | nil => contradiction
  | cons e p ih =>
    obtain ⟨a,l,b⟩ := e
    obtain ⟨rfl,h,t⟩ := consPath.mp hp
    have ab : arc G u b := ⟨l,h⟩
    by_cases e : p = []
    · subst p
      rw [← nilPath.mp t]
      exact .single ab
    exact .head ab (ih t e)

lemma reachHead (hp : follows G u v p) {e : Step n} (he : e ∈ p) :
    TransGen (arc G) u e.2.2 := by
  induction p generalizing u with
  | nil => contradiction
  | cons a p ih =>
    obtain ⟨a,l,b⟩ := a
    obtain ⟨rfl,h,t⟩ := consPath.mp hp
    have ab : arc G u b := ⟨l,h⟩
    rcases List.mem_cons.mp he with rfl|m
    · exact .single ab
    exact .head ab (ih t m)

lemma headEnd (hp : follows G u v p) {e : Step n} (he : e ∈ p) :
    ReflTransGen (arc G) e.2.2 v := by
  induction p generalizing u with
  | nil => contradiction
  | cons a p ih =>
    obtain ⟨a,l,b⟩ := a
    obtain ⟨_,_,t⟩ := consPath.mp hp
    rcases List.mem_cons.mp he with rfl|m
    · by_cases g : p = []
      · subst p
        rw [← nilPath.mp t]
      exact (reach t g).to_reflTransGen
    exact ih t m

lemma distinct (acy : ∀ a, ¬ TransGen (arc G) a a) (hp : follows G u v p)
    (hq : follows G v w q) : ∀ e ∈ p, ∀ f ∈ q, e.2.2 ≠ f.2.2 := by
  intro e he f hf eq
  have h := headEnd hp he
  rw [eq] at h
  exact acy v ((reachHead hq hf).trans_left h)

lemma selfCompat (acy : ∀ a, ¬ TransGen (arc G) a a) (hp : follows G u v p) :
    compatible p p := by
  induction p generalizing u with
  | nil => intro e he; contradiction
  | cons a p ih =>
    obtain ⟨a,l,b⟩ := a
    obtain ⟨_,_,t⟩ := consPath.mp hp
    have h : ∀ e ∈ p, e.2.2 ≠ b := by
      intro e he eq
      have r := reachHead t he
      rw [eq] at r
      exact acy _ r
    intro e he f hf eq
    rcases List.mem_cons.mp he with rfl|m <;> rcases List.mem_cons.mp hf with rfl|k
    · rfl
    · exact (h f k eq.symm).elim
    · exact (h e m eq).elim
    exact ih t e m f k eq

lemma symCompat (h : compatible p q) : compatible q p :=
  fun e he f hf eq => (h f hf e he eq.symm).symm

end NelpPairs.Trace
