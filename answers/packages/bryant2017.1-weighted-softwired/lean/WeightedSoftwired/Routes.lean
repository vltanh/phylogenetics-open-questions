module

public import WeightedSoftwired.Attainment
public import WeightedSoftwired.Reversal

@[expose] public section

namespace WeightedSoftwired

variable {A E : Type*} [DecidableEq A]

theorem feasible_shape (T : Display A E) (s : A) (n : ℕ) :
    feasible (shape T) s n ↔ feasible T s n := by
  induction T generalizing s n with
  | blank => rfl
  | tip => rfl
  | attach t P u it iu => simp only [shape,feasible,it,iu]

theorem shape_scores {B : Type*} [Fintype A] [Nonempty A] [DecidableEq E]
    (S : Finset B) (trees : B → Set (Display A E))
    (h : ∀ b ∈ S, (trees b).Nonempty ∧
      ∀ T ∈ trees b, embedded T ∧ observed T ∧ ∀ U ∈ trees b, shape T = shape U) :
    ∃ p : B → ℕ, represents S trees p := by
  classical
  have helper (b : B) : ∃ k, b ∈ S → ∀ U ∈ trees b, pars U k := by
    by_cases hb : b ∈ S
    · obtain ⟨T,hT⟩ := (h b hb).1
      obtain ⟨k,hk⟩ := pars_exists (shape T)
      refine ⟨k, fun _ U hu => ?_⟩
      rw [((h b hb).2 T hT).2.2 U hu] at hk
      simpa only [pars, feasible_shape] using hk
    · exact ⟨0,fun h' => False.elim (hb h')⟩
  choose p hp using helper
  exact ⟨p, fun b hb => ⟨(h b hb).1,fun U hU =>
    ⟨((h b hb).2 U hU).1,((h b hb).2 U hU).2.1,hp b hb U hU⟩⟩⟩

theorem fork_iff (P Q : Finset E) (T U : Display A E) (s : A) (n : ℕ) :
    feasible (fork P Q T U) s n ↔
      ∃ t u k j, feasible T t k ∧ feasible U u j ∧
        delta s t + delta s u + k+j ≤ n := by
  constructor
  · rintro ⟨a,j,u,⟨l,k,t,_,ht,he⟩,hu,h⟩
    exact ⟨t,u,k,j,ht,hu,by omega⟩
  · rintro ⟨t,u,k,j,ht,hu,h⟩
    exact ⟨k+delta s t,j,u,⟨0,k,t,trivial,ht,by omega⟩,hu,by omega⟩

theorem fork_tips (P Q : Finset E) (v w s : A) (n : ℕ) :
    feasible (fork P Q (.tip v) (.tip w)) s n ↔ delta s v + delta s w ≤ n := by
  rw [fork_iff]
  constructor
  · rintro ⟨t,u,k,j,ht,hu,h⟩
    change t = v at ht
    change u = w at hu
    subst t u
    omega
  · intro h
    exact ⟨v,w,0,0,rfl,rfl,by omega⟩

omit [DecidableEq A] in
theorem witness_routes (b : Bool) (x : Fin 4 → A) :
    embedded (routed b x) ∧ observed (routed b x) ∧
      arcs (routed b x) = switchingEdges b := by
  cases b <;>
    simp [routed, fork, embedded, observed, arcs] <;>
    decide

theorem routed_feasible (b : Bool) (x : Fin 4 → A) (s : A) (n : ℕ) :
    feasible (routed b x) s n ↔ ∃ t u, routedCost b x s t u ≤ n := by
  cases b with
  | false =>
    simp only [routed, routedCost, Bool.false_eq_true, ite_false]
    rw [fork_iff]
    simp only [fork_tips]
    constructor
    · rintro ⟨t,u,k,j,ht,hu,h⟩
      exact ⟨t,u,by omega⟩
    · rintro ⟨t,u,h⟩
      exact ⟨t,u,_,_,le_rfl,le_rfl,by omega⟩
  | true =>
    simp only [routed,routedCost,ite_true]
    rw [fork_iff]
    constructor
    · rintro ⟨z,t,k,j,hz,ht,h⟩
      change z = x 0 at hz
      subst z
      rw [fork_iff] at ht
      obtain ⟨q,u,l,m,hq,hu,hh⟩ := ht
      change q = x 2 at hq
      subst q
      rw [fork_tips] at hu
      exact ⟨t,u,by omega⟩
    · rintro ⟨t,u,h⟩
      refine ⟨x 0,t,0,delta t (x 2)+delta t u+(delta u (x 1)+delta u (x 3)),rfl,?_,by omega⟩
      rw [fork_iff]
      refine ⟨x 2,u,0,delta u (x 1)+delta u (x 3),rfl,?_,by omega⟩
      exact (fork_tips _ _ _ _ _ _).mpr le_rfl

theorem routed_sum (b : Bool) (code : Bool → A) (χ : Fin 4 → Bool) (x : Fin 3 → A) :
    codedChanges b (codedExtension code χ x) =
      routedCost b (code ∘ χ) (x 0) (x 1) (x 2) := by
  cases b <;>
    norm_num [routedCost,codedChanges,reducedEdges,delta,codedExtension,
      Finset.sum_insert, Function.comp_def, Fin.val_ofNat] <;> omega

theorem routed_parsimony [Fintype A] [Nonempty A] (b : Bool)
    (code : Bool → A) (χ : Fin 4 → Bool) :
    pars (routed b (code ∘ χ)) (codedScore code b χ) := by
  let f (x : Fin 3 → A) := codedChanges b (codedExtension code χ x)
  unfold codedScore natMin
  constructor
  · obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    refine ⟨x 0, (routed_feasible _ _ _ _).mpr ⟨x 1,x 2,?_⟩⟩
    exact ((routed_sum b code χ x).symm.trans hx.symm).le
  · intro s n hn
    obtain ⟨t,u,h⟩ := (routed_feasible _ _ _ _).mp hn
    let x := ![s,t,u]
    exact (Finset.inf'_le f (Finset.mem_univ x)).trans
      ((routed_sum b code χ x).le.trans h)


theorem routed_profile [Fintype A] [Nontrivial A] (b : Bool)
    (code : Bool → A) (hi : Function.Injective code) (χ : Fin 4 → Bool) :
    (∀ θ, validRates θ → probability (routed b (code ∘ χ)) θ ≤
      1 / alphabet A ^ (reducedParsimony b χ + 1)) ∧
    ∃ θ, validRates θ ∧ probability (routed b (code ∘ χ)) θ =
      1 / alphabet A ^ (reducedParsimony b χ + 1) := by
  obtain ⟨he,ho,_⟩ := witness_routes b (code ∘ χ)
  rw [← alphabet_invariance code hi]
  exact tree_profile _ he ho _ (routed_parsimony b code χ)

end WeightedSoftwired
