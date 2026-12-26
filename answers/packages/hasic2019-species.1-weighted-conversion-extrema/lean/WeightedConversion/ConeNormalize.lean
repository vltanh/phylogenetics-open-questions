import WeightedConversion.ConeLower

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

theorem spans_dup_left {S : Tree α} (R Q : History S) (h : spans R) :
    spans (.dup R Q) := by
  simp [spans,cover,h.1,h.2]

theorem spans_dup_right {S : Tree α} (R Q : History S) (h : spans Q) :
    spans (.dup R Q) := by
  simp [spans,cover,h.1,h.2]

theorem spans_split_iff {A B : Tree α} (R : History A) (Q : History B) :
    spans (.split R Q) ↔ R.project ≠ none ∧ Q.project ≠ none := by
  cases hR : R.project <;> cases hQ : Q.project <;> simp [spans,cover,hR,hQ]

theorem leaf_live_spans {S : Tree α} (R : History S)
    (hS : ∃ a, S = .leaf a) (hp : R.project ≠ none) : spans R := by
  revert hS hp
  induction R with
  | loss S => intro _ hp; exact False.elim (hp rfl)
  | tip a => intro _ _; exact ⟨rfl,rfl⟩
  | dup R Q ihR ihQ =>
    intro hS hp
    by_cases hR : R.project = none
    · have hQ : Q.project ≠ none := by
        intro hQ
        apply hp
        simp [History.project,hR,hQ,merge]
      exact spans_dup_right R Q (ihQ hS hQ)
    · exact spans_dup_left R Q (ihR hS hR)
  | split R Q ihR ihQ =>
    rintro ⟨a,h⟩ _
    cases h

/-- A normal observed lineage that does not span an internal species cell
must immediately speciate, with exactly one observed daughter. -/
theorem normal_nonspanning {A B : Tree α} (R : History (.fork A B))
    (h : Normal R) (hp : R.project ≠ none) (hs : ¬ spans R) :
    ∃ X : History A, ∃ Y : History B,
      R = .split X Y ∧ Normal X ∧ Normal Y ∧
        ((X.project = none ∧ Y.project ≠ none) ∨
         (X.project ≠ none ∧ Y.project = none)) := by
  cases R with
  | loss S => exact False.elim (hp rfl)
  | dup R Q =>
    rcases h.2.2.2.2 with hR | hQ
    · exact False.elim (hs (spans_dup_left R Q hR))
    · exact False.elim (hs (spans_dup_right R Q hQ))
  | split X Y =>
    refine ⟨X,Y,rfl,h.1,h.2,?_⟩
    by_cases hx : X.project = none
    · left
      refine ⟨hx,?_⟩
      intro hy
      exact hp ((merge_none_iff X.project Y.project).mpr ⟨hx,hy⟩)
    · right
      refine ⟨hx,?_⟩
      by_contra hy
      exact hs ((spans_split_iff X Y).mpr ⟨hx,hy⟩)

/-- Every failure of the concrete normal form has a lowest offending
duplication, with normal children, inside an actual typed context. -/
theorem find_bad_dup {S : Tree α} (R : History S) (h : ¬ Normal R) :
    ∃ T : Tree α, ∃ K : Context S T, ∃ X Y : History T,
      R = K.fill (.dup X Y) ∧ Normal X ∧ Normal Y ∧
        ¬ (X.project ≠ none ∧ Y.project ≠ none ∧ (spans X ∨ spans Y)) := by
  induction R with
  | loss S => exact False.elim (h trivial)
  | tip a => exact False.elim (h trivial)
  | dup R Q ihR ihQ =>
    by_cases hr : Normal R
    · by_cases hq : Normal Q
      · refine ⟨_,.hole _,R,Q,rfl,hr,hq,?_⟩
        intro hk
        exact h ⟨hr,hq,hk.1,hk.2.1,hk.2.2⟩
      · rcases ihQ hq with ⟨T,K,X,Y,he,hX,hY,hbad⟩
        refine ⟨T,.dupR R K,X,Y,?_,hX,hY,hbad⟩
        exact congrArg (fun U => History.dup R U) he
    · rcases ihR hr with ⟨T,K,X,Y,he,hX,hY,hbad⟩
      refine ⟨T,.dupL K Q,X,Y,?_,hX,hY,hbad⟩
      exact congrArg (fun U => History.dup U Q) he
  | split R Q ihR ihQ =>
    by_cases hr : Normal R
    · have hq : ¬ Normal Q := fun hq => h ⟨hr,hq⟩
      rcases ihQ hq with ⟨T,K,X,Y,he,hX,hY,hbad⟩
      refine ⟨T,.splitR R K,X,Y,?_,hX,hY,hbad⟩
      exact congrArg (fun U => History.split R U) he
    · rcases ihR hr with ⟨T,K,X,Y,he,hX,hY,hbad⟩
      refine ⟨T,.splitL K Q,X,Y,?_,hX,hY,hbad⟩
      exact congrArg (fun U => History.split U Q) he

theorem improve_bad_dup {S T : Tree α} (K : Context S T) (R Q : History T)
    (hR : Normal R) (hQ : Normal Q)
    (hbad : ¬ (R.project ≠ none ∧ Q.project ≠ none ∧ (spans R ∨ spans Q)))
    (P : Pairing (K.fill (.dup R Q))) : Improves P := by
  by_cases hpR : R.project = none
  · exact remove_hidden_left K R Q hR hpR hQ P
  by_cases hpQ : Q.project = none
  · exact remove_hidden_right K R Q hR hQ hpQ P
  have hsR : ¬ spans R := fun hs => hbad ⟨hpR,hpQ,Or.inl hs⟩
  have hsQ : ¬ spans Q := fun hs => hbad ⟨hpR,hpQ,Or.inr hs⟩
  cases T with
  | leaf a => exact False.elim (hsR (leaf_live_spans R ⟨a,rfl⟩ hpR))
  | fork A B =>
    rcases normal_nonspanning R hR hpR hsR with ⟨X,E,rfl,hX,hE,hdirR⟩
    rcases normal_nonspanning Q hQ hpQ hsQ with ⟨Y,F,rfl,hY,hF,hdirQ⟩
    rcases hdirR with ⟨hx,he⟩ | ⟨hx,he⟩
    · rcases hdirQ with ⟨hy,hf⟩ | ⟨hy,hf⟩
      · exact lower_right K E F X Y hX hx hY hy P
      · apply improves_swap K (.split X E) (.split Y F) P
        intro J
        exact remove_surplus K Y E F X hF hf hX hx J
    · rcases hdirQ with ⟨hy,hf⟩ | ⟨hy,hf⟩
      · exact remove_surplus K X F E Y hE he hY hy P
      · exact lower_left K X Y E F hE he hF hf P

theorem improve_non_normal {S : Tree α} (R : History S) (h : ¬ Normal R)
    (P : Pairing R) : Improves P := by
  rcases find_bad_dup R h with ⟨T,K,X,Y,rfl,hX,hY,hbad⟩
  exact improve_bad_dup K X Y hX hY hbad P

/-- General Pareto normalization over all finite histories. Every step is an
explicit context edit above and strictly decreases duplication-cell mass.
No pre-existing normalization theorem is assumed. -/
theorem normalize {S : Tree α} (R : History S) (P : Pairing R) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Normal Q ∧ OptionIso R.project Q.project ∧ Dominates P J := by
  have aux : ∀ n : ℕ, ∀ T : History S, mass T = n → ∀ I : Pairing T,
      ∃ Q : History S, ∃ J : Pairing Q,
        Normal Q ∧ OptionIso T.project Q.project ∧ Dominates I J := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hT I
      by_cases hn : Normal T
      · exact ⟨T,I,hn,optionIso_refl T.project,dominates_refl I⟩
      · rcases improve_non_normal T hn I with ⟨U,J,hp,hm,hd⟩
        have hlt : mass U < n := by simpa only [hT] using hm
        rcases ih (mass U) hlt U rfl J with ⟨Q,K,hQ,hproj,hdom⟩
        exact ⟨Q,K,hQ,optionIso_trans hp hproj,dominates_trans hd hdom⟩
  exact aux (mass R) R rfl P

/-- For arbitrary gene topology and every finite completion, costs c≥d admit
an LCA-mapped loss-extension of no greater cost. Pure loss extension remains
allowed; this does not assert optimality of the minimal-loss history. -/
theorem weighted_normalization {S : Tree α} (R : History S) (P : Pairing R)
    (d l c : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l) (hcd : d ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Normal Q ∧ OptionIso R.project Q.project ∧ J.cost d l c ≤ P.cost d l c := by
  rcases normalize R P with ⟨Q,J,hQ,hproj,hdom⟩
  exact ⟨Q,J,hQ,hproj,dominated_cost P J hdom d l c hd hl hcd⟩

end Cone
end WeightedConversion
