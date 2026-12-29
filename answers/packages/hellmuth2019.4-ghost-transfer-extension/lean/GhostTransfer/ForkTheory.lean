module

public import GhostTransfer.ForkPaths

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Forks

omit [DecidableEq S] in
theorem monotone {x y : Socket V S} (h : (net I).path x y) :
    (net I).day x ≤ (net I).day y := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (rising I _ _ e).le

omit [DecidableEq S] in
theorem after {u v : V} (h : I.depth u < I.depth v) :
    (net I).day (.gene u) < (net I).day (.gene v) := by
  have hd : (I.depth u : ℚ)+1 ≤ I.depth v := by exact_mod_cast Nat.succ_le_of_lt h
  linarith [(gene_day I u).2,(gene_day I v).1]

omit [DecidableEq S] in
theorem apart_nodes {v : V} (t : I.crossed v = true) :
    ¬ (net I).path (.gene (I.parent v)) (.gene v) := by
  have h := I.parent_depth v (transferred_ne_root I t)
  intro p
  rcases Relation.ReflTransGen.cases_tail p with e|⟨x,px,e⟩
  · exact ne_of_lt h (congrArg I.depth (Socket.gene.inj e.symm))
  · have eq : x = .crown :=
      (show x = attach I v from e).trans (attach_top I (.inr t))
    rw [eq] at px
    have a := monotone I px
    have b := (gene_day I (I.parent v)).1
    have c : (0:ℚ) ≤ I.depth (I.parent v) := by positivity
    have z : (net I).day .crown = 0 := rfl
    linarith

omit [DecidableEq S] in
theorem finish_above {u v : V} (e : (net I).above (image I u) (image I v)) :
    (net I).path (finish (image I u)) (finish (image I v)) := by
  rcases e with h|p
  · rw [h]
    exact .refl
  · exact p.trans (through I v)

omit [DecidableEq S] in
/-- `lem:forkcross` Leaf safety separates every transfer in the paired hybrid construction. -/
theorem incomparable (safe : Safe I) {v : V} (h : I.crossed v = true) :
    ¬ (net I).above (image I (I.parent v)) (image I v) ∧
    ¬ (net I).above (image I v) (image I (I.parent v)) := by
  have hi := parent_internal I (transferred_ne_root I h)
  constructor
  · intro e
    have p := finish_above I e
    by_cases l : I.event v = .leaf
    · rw [lf I v l] at p
      exact safe v h l ((exact_support I _ _).mp p)
    · rw [vf I _ hi,vf I _ l] at p
      exact apart_nodes I h p
  · intro e
    have p := finish_above I e
    rw [vf I _ hi] at p
    exact not_lt_of_ge (monotone I ((gene_down I v).trans p))
      (after I (I.parent_depth _ (transferred_ne_root I h)))

omit [DecidableEq S] in
/-- `lem:forkdated` The paired hybrid construction reconciles the full input and preserves strict vertical ancestry. -/
theorem dated (safe : Safe I) :
    Dated I (net I) (image I) (geneTime I) (arrival I) ∧
      ∀ u v, Relation.TransGen (VEdge I) u v → image I u ≠ image I v := by
  refine ⟨⟨lf I,fun _ h => separation I h,?_,?_,?_,fun _ _ h p => gene_edge_dated I h p,
    fun _ _ h => synchronous I h⟩,fun _ _ h => disjoint_images I h⟩
  · intro u l s
    exact ⟨arrival I u,by simp [image,l,s],event_day I l s⟩
  · intro u v h
    exact ⟨.inr (strict_path I h),fun e => (disjoint_images I h e).elim⟩
  · intro v h
    obtain ⟨a,b⟩ := incomparable I safe h
    exact ⟨a,b,landing_day I h,landing_above I v⟩

/-- `thm:forks` Leaf safety gives a simple dated exact-support host with two hybrids per species. -/
theorem construction (hs : 2 ≤ Fintype.card S) (safe : Safe I) :
    (net I).Standard ∧ Dated I (net I) (image I) (geneTime I) (arrival I) ∧
      ExactSupport I (net I) (image I) ∧
      (∀ u v, Relation.TransGen (VEdge I) u v → image I u ≠ image I v) ∧
      (net I).hybrids.card = 2 * Fintype.card S ∧
      (net I).excess = 2 * Fintype.card (Leaf I) + (donors I).card := by
  obtain ⟨r,v⟩ := dated I safe
  exact ⟨standard I hs,r,exact_support I,v,count I⟩

end Forks

end
end GhostTransfer
