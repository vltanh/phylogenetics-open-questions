import WeightedConversion.GeneralHidden

namespace WeightedConversion
namespace General

variable {α : Type*} [DecidableEq α]

/-- Locate the actual hidden duplication occurrence counted at a given cell. -/
theorem find_hidden_at {S U : Tree α} (R : Marked S) (h : U ∈ R.hiddenDups) :
    ∃ K : Context S U, ∃ A B : Marked U,
      R = K.fill (.dup A B) ∧ (A.live = false ∨ B.live = false) := by
  induction R with
  | loss S b => simp [Marked.hiddenDups] at h
  | tip a => simp [Marked.hiddenDups] at h
  | @dup T A B ihA ihB =>
    have descend (hh : U ∈ A.hiddenDups ∨ U ∈ B.hiddenDups) :
        ∃ K : Context T U, ∃ X Y : Marked U,
          Marked.dup A B = K.fill (.dup X Y) ∧ (X.live = false ∨ Y.live = false) := by
      rcases hh with ha | hb
      · rcases ihA ha with ⟨K,X,Y,rfl,hxy⟩
        exact ⟨.dupL K B,X,Y,rfl,hxy⟩
      · rcases ihB hb with ⟨K,X,Y,rfl,hxy⟩
        exact ⟨.dupR A K,X,Y,rfl,hxy⟩
    by_cases hl : A.live = true ∧ B.live = true
    · apply descend
      simpa [Marked.hiddenDups,hl.1,hl.2,Multiset.mem_add] using h
    · have hd : A.live = false ∨ B.live = false := by
        cases ha : A.live <;> cases hb : B.live <;> simp_all
      have hc : A.live && B.live = false := by
        cases ha : A.live <;> cases hb : B.live <;> simp_all
      have hh : U = T ∨ U ∈ A.hiddenDups ∨ U ∈ B.hiddenDups := by
        simpa [Marked.hiddenDups,hc,Multiset.mem_add,or_assoc] using h
      rcases hh with rfl | hh
      · exact ⟨.hole T,A,B,rfl,hd⟩
      · exact descend hh
  | @split T V A B ihA ihB =>
    rcases Multiset.mem_add.mp h with ha | hb
    · rcases ihA ha with ⟨K,X,Y,rfl,hxy⟩
      exact ⟨.splitL K B,X,Y,rfl,hxy⟩
    · rcases ihB hb with ⟨K,X,Y,rfl,hxy⟩
      exact ⟨.splitR A K,X,Y,rfl,hxy⟩

/-- Failure of the reservation property exposes a literal extinct child
containing no marked recipient. -/
theorem find_unprotected {S : Tree α} (R : Marked S) (h : ¬ R.Protected) :
    ∃ U : Tree α, ∃ K : Context S U, ∃ A B : Marked U,
      R = K.fill (.dup A B) ∧
      ((A.live = false ∧ A.C = 0) ∨ (B.live = false ∧ B.C = 0)) := by
  classical
  induction R with
  | loss S b => exact False.elim (h trivial)
  | tip a => exact False.elim (h trivial)
  | @dup T A B ihA ihB =>
    by_cases ha : A.Protected
    · by_cases hb : B.Protected
      · by_cases hA : A.live = false ∧ A.C = 0
        · exact ⟨T,.hole T,A,B,rfl,Or.inl hA⟩
        · by_cases hB : B.live = false ∧ B.C = 0
          · exact ⟨T,.hole T,A,B,rfl,Or.inr hB⟩
          · apply False.elim
            apply h
            refine ⟨ha,hb,?_,?_⟩
            · intro hel
              by_contra hc
              exact hA ⟨hel,by omega⟩
            · intro hel
              by_contra hc
              exact hB ⟨hel,by omega⟩
      · rcases ihB hb with ⟨U,K,X,Y,rfl,hxy⟩
        exact ⟨U,.dupR A K,X,Y,rfl,hxy⟩
    · rcases ihA ha with ⟨U,K,X,Y,rfl,hxy⟩
      exact ⟨U,.dupL K B,X,Y,rfl,hxy⟩
  | split A B ihA ihB =>
    by_cases ha : A.Protected
    · have hb : ¬ B.Protected := fun hb => h ⟨ha,hb⟩
      rcases ihB hb with ⟨U,K,X,Y,rfl,hxy⟩
      exact ⟨U,.splitR A K,X,Y,rfl,hxy⟩
    · rcases ihA ha with ⟨U,K,X,Y,rfl,hxy⟩
      exact ⟨U,.splitL K B,X,Y,rfl,hxy⟩

/-- Every failure of the all-weight reduced form has a concrete lower-D edit
of no higher cost. This statement assumes no rewrite or reachability oracle. -/
theorem reduce_step {S : Tree α} (R : Marked S) (hr : R.Legal) (hn : ¬ R.Reduced)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ Q : Marked S, Q.Legal ∧ Q.project = R.project ∧
      Q.erase.D < R.erase.D ∧ Q.cost d l c ≤ R.cost d l c := by
  classical
  by_cases hh : R.NoHiddenConverted
  · have hp : ¬ R.Protected := fun hp => hn ⟨hh,hp⟩
    rcases find_unprotected R hp with ⟨U,K,A,B,rfl,hbad⟩
    rcases hbad with ⟨ha,hca⟩ | ⟨hb,hcb⟩
    · exact ⟨K.fill B,prune_unmarked_left K A B ha hca hr hh d l c hd hl⟩
    · exact ⟨K.fill A,prune_unmarked_right K A B hb hcb hr hh d l c hd hl⟩
  · unfold Marked.NoHiddenConverted at hh
    push_neg at hh
    rcases hh with ⟨U,hU,hC⟩
    rcases find_hidden_at R hU with ⟨K,A,B,rfl,hdead⟩
    have hx : ∃ Q : Marked S,
        Q.project = (K.fill (.dup A B)).project ∧
        Q.dups+{U} = (K.fill (.dup A B)).dups ∧
        Q.losses+{U} = (K.fill (.dup A B)).losses ∧
        Q.converted+{U} = (K.fill (.dup A B)).converted := by
      rcases hdead with ha | hb
      · exact cancel_hidden_left K A B ((Marked.live_false_iff A).mp ha) hC
      · exact cancel_hidden_right K A B ((Marked.live_false_iff B).mp hb) hC
    rcases hx with ⟨Q,hp,hD,hL,hC⟩
    have hlegal := cancel_legal (K.fill (.dup A B)) Q hr hD hC
    have hcost := cancel_cost (K.fill (.dup A B)) Q hD hL hC d l c
    have hcount := congrArg Multiset.card hD
    simp only [Multiset.card_add,Multiset.card_singleton] at hcount
    change Q.erase.D+1 = (K.fill (.dup A B)).erase.D at hcount
    exact ⟨Q,hlegal,hp,by omega,by linarith⟩

/-- Strong induction on the actual duplication count terminates at a reduced
marked history for every nonnegative weight triple, including zero costs. -/
theorem reduce {S : Tree α} (R : Marked S) (hr : R.Legal)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ Q : Marked S, Q.Legal ∧ Q.Reduced ∧ Q.project = R.project ∧
      Q.cost d l c ≤ R.cost d l c := by
  have aux : ∀ n : ℕ, ∀ T : Marked S, T.erase.D = n → T.Legal →
      ∃ Q : Marked S, Q.Legal ∧ Q.Reduced ∧ Q.project = T.project ∧
        Q.cost d l c ≤ T.cost d l c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hT hlegal
      by_cases hred : T.Reduced
      · exact ⟨T,hlegal,hred,rfl,le_rfl⟩
      · rcases reduce_step T hlegal hred d l c hd hl hc with ⟨U,hU,hp,hD,hcost⟩
        have hlt : U.erase.D < n := by simpa only [hT] using hD
        rcases ih U.erase.D hlt U rfl hU with ⟨Q,hQ,hred,hproj,hmin⟩
        exact ⟨Q,hQ,hred,hproj.trans hp,le_trans hmin hcost⟩
  exact aux R.erase.D R rfl hr

/-- Every reconciliation has a no-more-expensive witness with at most
2(n−1) duplications, uniformly over all nonnegative event costs. -/
theorem bounded_history {S : Tree α} (R : History S) (P : Pairing R)
    (hLive : R.project ≠ none) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Q.project = R.project ∧ J.cost d l c ≤ P.cost d l c ∧
      Q.D ≤ 2 * (Cone.observedSize R.project - 1) := by
  have hmark := (Marked.mark_pairing R P).1
  rcases reduce (Marked.mark R P.converted) hmark d l c hd hl hc with
    ⟨Q,hQ,hred,hproj,hcost⟩
  have hp : Q.project = R.project := by simpa [Marked.project] using hproj
  have hqlive : Q.live = true := by
    have hqn : Q.project ≠ none := fun he => hLive (hp.symm.trans he)
    rw [Marked.live_project]
    cases he : Q.erase.project <;> simp_all [Marked.project]
  have hbound := Marked.reduced_duplication_bound Q hQ hred hqlive
  refine ⟨Q.erase,Q.pairing hQ,hp,?_,?_⟩
  · simpa only [Marked.pairing_cost,Marked.mark_cost] using hcost
  · simpa only [hp] using hbound

end General
end WeightedConversion
