module

public import TreeHMMSpacers.Defs

public section

open scoped BigOperators

namespace TreeHMMSpacers

private def prune {S : Type} [Fintype S] {k : ℕ} (step : ℝ → S → S → ℝ)
    (evidence : Fin k → S → ℝ) : Tree k → S → ℝ
  | .leaf i, x => evidence i x
  | .branch d l e r, x =>
      (∑ y, step d x y * prune step evidence l y) *
      (∑ y, step e x y * prune step evidence r y)

private theorem evidence_eq_prune {S : Type} [Fintype S] {k : ℕ}
    (step : ℝ → S → S → ℝ) (evidence : Fin k → S → ℝ) (t : Tree k) :
    evidenceAt step evidence t = prune step evidence t := by
  induction t with
  | leaf i => rfl
  | branch d l e r hl hr =>
    funext x
    simp only [evidenceAt, prune, hl, hr, tsum_fintype]

private def optionWeight {S : Type} [DecidableEq S] (e : Option S) (x : S) : ℝ :=
  match e with
  | none => 1
  | some a => if a = x then 1 else 0

private theorem marginal_eq_prune {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}
    (p : FiniteProcess S) (evidence : Fin k → Option S) (t : Tree k) :
    columnMarginal p evidence t =
      ∑ x, p.pi x * prune (finiteStep p.generator) (fun i => optionWeight (evidence i)) t x := by
  have h (tree : Tree k) : columnLikelihood p evidence tree =
      prune (finiteStep p.generator) (fun i => optionWeight (evidence i)) tree := by
    induction tree with
    | leaf i => rfl
    | branch d l e r hl hr =>
      funext x
      simp only [columnLikelihood, prune, hl, hr]
  simp only [columnMarginal, h]

private theorem sum_triple {S T U : Type} [Fintype S] [Fintype T] [Fintype U]
    (f : S → ℝ) (g : T → ℝ) (h : U → ℝ) :
    (∑ x : S × T × U, f x.1 * g x.2.1 * h x.2.2) = (∑ x, f x) * (∑ y, g y) * ∑ z, h z := by
  simp only [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]

private theorem prune_triple {S T U : Type} [Fintype S] [Fintype T] [Fintype U] {k : ℕ}
    (f : ℝ → S → S → ℝ) (g : ℝ → T → T → ℝ) (h : ℝ → U → U → ℝ)
    (a : Fin k → S → ℝ) (b : Fin k → T → ℝ) (c : Fin k → U → ℝ)
    (t : Tree k) (x : S × T × U) :
    prune (fun s (x y : S × T × U) => f s x.1 y.1 * g s x.2.1 y.2.1 * h s x.2.2 y.2.2)
        (fun i z => a i z.1 * b i z.2.1 * c i z.2.2) t x =
      prune f a t x.1 * prune g b t x.2.1 * prune h c t x.2.2 := by
  induction t generalizing x with
  | leaf i => rfl
  | branch d l e r hl hr =>
    have splitAt (s : ℝ) (t : Tree k) (ih : ∀ y : S × T × U,
        prune (fun s (x y : S × T × U) => f s x.1 y.1 * g s x.2.1 y.2.1 * h s x.2.2 y.2.2)
          (fun i z => a i z.1 * b i z.2.1 * c i z.2.2) t y =
          prune f a t y.1 * prune g b t y.2.1 * prune h c t y.2.2) :
        (∑ y : S × T × U, (f s x.1 y.1 * g s x.2.1 y.2.1 * h s x.2.2 y.2.2) *
          prune (fun s (x y : S × T × U) => f s x.1 y.1 * g s x.2.1 y.2.1 * h s x.2.2 y.2.2)
            (fun i z => a i z.1 * b i z.2.1 * c i z.2.2) t y) =
        (∑ y, f s x.1 y * prune f a t y) *
        (∑ y, g s x.2.1 y * prune g b t y) *
        ∑ y, h s x.2.2 y * prune h c t y := by
      rw [← sum_triple]
      apply Finset.sum_congr rfl
      intro y _
      rw [ih]
      ring
    simp only [prune]
    rw [splitAt d l hl, splitAt e r hr]
    ring

private theorem prune_zero {S : Type} [Fintype S] {k : ℕ}
    (step : ℝ → S → S → ℝ) (evidence : Fin k → S → ℝ) (i : Fin k)
    (h : ∀ x, evidence i x = 0) (t : Tree k) (hi : i ∈ t.labels) (x : S) :
    prune step evidence t x = 0 := by
  induction t generalizing x with
  | leaf j =>
    have hji : i = j := List.mem_singleton.mp hi
    subst j
    exact h x
  | branch d l e r hl hr =>
    change i ∈ l.labels ++ r.labels at hi
    rcases List.mem_append.mp hi with hleft | hright
    · simp [prune, hl hleft]
    · simp [prune, hr hright]

/-- Pruning the independent match signal, delete signal and residue processes gives the site factor. -/
theorem scaffoldFactor
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (c : ColumnClass A) (t : Tree k) (r r' : Fin k → Bool)
    (y : Fin k → Option A) (_hc : c.Valid) (ht : t.Valid) :
    let atom : (Bool × Bool × A) → ℝ := fun (b,d,a) =>
      c.matchSignal.pi b * c.deleteSignal.pi d * c.residue.pi a
    let step : ℝ → (Bool × Bool × A) → (Bool × Bool × A) → ℝ :=
      fun s (b,d,a) (b',d',a') =>
        finiteStep c.matchSignal.generator s b b' *
        finiteStep c.deleteSignal.generator s d d' *
        finiteStep c.residue.generator s a a'
    let leafObs : (Bool × Bool × A) → Bool → Bool × Option A :=
      fun (b,d,a) track =>
        (if (if track then b else d) then !track else track, if track then some a else none)
    scaffoldEmission c t r r' y =
      evidenceTreeMass atom step t (fun i x => if leafObs x (r i) = (r' i,y i) then 1 else 0) := by
  dsimp only
  unfold scaffoldEmission evidenceTreeMass
  simp only [tsum_fintype, evidence_eq_prune]
  split_ifs with hs
  · have he : (fun (i : Fin k) (x : Bool × Bool × A) =>
          if ((if (if r i then x.1 else x.2.1) then !(r i) else r i),
            if r i then some x.2.2 else none) = (r' i, y i) then (1 : ℝ) else 0) =
        fun i x =>
          optionWeight (if r i then some (r i != r' i) else none) x.1 *
          optionWeight (if r i then none else some (r i != r' i)) x.2.1 *
          optionWeight (y i) x.2.2 := by
      funext i x
      rcases x with ⟨u,v,a⟩
      have hk := hs i
      cases hri : r i <;> cases hrj : r' i <;> cases hye : y i <;>
        cases u <;> cases v <;> simp_all [optionWeight]
      all_goals exact if_congr eq_comm rfl rfl
    rw [he]
    simp_rw [marginal_eq_prune, prune_triple]
    rw [← sum_triple]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    have hzero (x : Bool × Bool × A) :
        (if ((if (if r i then x.1 else x.2.1) then !(r i) else r i),
          if r i then some x.2.2 else none) = (r' i, y i) then (1 : ℝ) else 0) = 0 := by
      apply ite_eq_right
      intro he
      have hsecond := congrArg (Option.isSome ∘ Prod.snd) he
      apply hi
      cases hr : r i <;> simpa [hr, Function.comp_def] using hsecond.symm
    exact (Finset.sum_eq_zero fun x _ => by
      rw [prune_zero _ _ i hzero t (ht.2.2.1 i) x, mul_zero]).symm

end TreeHMMSpacers
