module

public import SparseBirooted.Expansion

@[expose] public section

namespace SparseBirooted

variable {α : Type}

/-- `thm:balanced` Each round adds six taxa and two records. -/
theorem balance_size (L : List α) (Q : List (Quartet α)) (x y : α) (p : Nat) :
    (balancedTaxa L p).length = L.length + 6*p ∧
    (balancedInput Q x y p).length = Q.length + 2*p := by
  induction p with
  | zero => simp [balancedTaxa, balancedInput]
  | succ p ih =>
    simp only [balancedTaxa, balancedInput, fanLabels, List.length_cons]
    constructor <;> omega

variable [DecidableEq α]

/-- `thm:balanced` Each reference gains one occurrence per round. -/
theorem balance_frequency (Q : List (Quartet α)) (x y : α) (hne : x ≠ y) (p : Nat) :
    occurrences (.inl x) (balancedInput Q x y p) = occurrences x Q + p ∧
    occurrences (.inl y) (balancedInput Q x y p) = occurrences y Q + p := by
  induction p with
  | zero => simp [occurrences,balancedInput,List.countP_map,Function.comp_def,Quartet.Uses,Quartet.map]
  | succ p ih =>
    simp only [balancedInput, occurrences, List.countP_cons] at ih ⊢
    have fx : (fan x p false).Uses (.inl x) := .inl rfl
    have fy : (fan y p true).Uses (.inl y) := .inl rfl
    have nx : ¬(fan y p true).Uses (.inl x) := by simp [Quartet.Uses,fan,tip,hne]
    have ny : ¬(fan x p false).Uses (.inl y) := by simp [Quartet.Uses,fan,tip,hne.symm]
    simp only [decide_eq_true_eq, fx, fy, nx, ny, ↓reduceIte]
    constructor <;> omega

/-- `thm:balanced` Balanced expansion leaves the slack invariant. -/
theorem balance_slack (L : List α) (Q : List (Quartet α)) (x y : α)
    (hne : x ≠ y) (p : Nat) :
    slack (balancedTaxa L p) (balancedInput Q x y p) (.inl x) (.inl y) = slack L Q x y := by
  obtain ⟨hx,hy⟩ := balance_frequency Q x y hne p
  unfold slack
  rw [hx,hy,(balance_size L Q x y p).1]
  omega

/-- `thm:balanced` A fixed power of the slack fits within the expanded taxon count at polynomial cost. -/
theorem balanced_power (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (d : Nat) :
    let p := slack L Q x y ^ d
    (Consistent (balancedTaxa L p) (balancedInput Q x y p) ↔ Consistent L Q) ∧
    slack (balancedTaxa L p) (balancedInput Q x y p) (.inl x) (.inl y) ^ d ≤
      (balancedTaxa L p).length ∧
    (balancedTaxa L p).length ≤ L.length + 6 * (6 * Q.length + 2)^d ∧
    (balancedInput Q x y p).length ≤ Q.length + 2 * (6 * Q.length + 2)^d := by
  dsimp
  have hs : slack L Q x y ≤ 6 * Q.length + 2 := by
    have hx := occurrence_le_length Q x
    have hy := occurrence_le_length Q y
    unfold slack
    omega
  have hp := power_mono _ _ d hs
  refine ⟨balanced_equivalence L Q x y g _, ?_⟩
  rw [balance_slack L Q x y g.distinct, (balance_size L Q x y _).1, (balance_size L Q x y _).2]
  exact ⟨by omega,by omega,by omega⟩

/-- `thm:ambient` Unobserved fresh taxa preserve consistency. -/
theorem ambient_iff (L : List α) (Q : List (Quartet α)) (x : α)
    (hx : x ∈ L) (p : Nat) : Consistent (padTaxa L p) (ambient Q) ↔ Consistent L Q := by
  let test : Padded α → Bool := fun z => match z with | .inl _ => true | .inr _ => false
  have he (n : Nat) : (padTaxa L n).filter test = L.map Sum.inl := by
    induction n with
    | zero => simp [padTaxa,test,List.filter_map,Function.comp_def]
    | succ i ih => simp [List.filter_append,ih,show test (.inr (i,false)) = false by rfl,
        show test (.inr (i,true)) = false by rfl]
  have hall : ∀ t ∈ ambient Q, ∀ v, t.Uses v → test v = true := by
    intro t ht v hv
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ht
    cases v with
    | inl v => rfl
    | inr v => simp [Quartet.Uses,Quartet.map] at hv
  rw [ignore_unused _ _ test (.inl x) ((mem_padTaxa_inl ..).mpr hx) rfl hall, he]
  exact tag_equivalence _ _ x hx

/-- `thm:ambient` A fixed power of the larger reference frequency fits within the ambient label count. -/
theorem ambient_power (L : List α) (Q : List (Quartet α)) (x y : α)
    (hx : x ∈ L) (d : Nat) :
    let p := max (occurrences x Q) (occurrences y Q) ^ d
    (Consistent (padTaxa L p) (ambient Q) ↔ Consistent L Q) ∧
    (ambient Q).length = Q.length ∧
    (∀ v, occurrences (.inl v) (ambient Q) = occurrences v Q) ∧
    max (occurrences (.inl x) (ambient Q)) (occurrences (.inl y) (ambient Q)) ^ d ≤
      (padTaxa L p).length ∧
    (padTaxa L p).length ≤ L.length + 2 * Q.length ^ d := by
  dsimp
  have hv (v : α) : occurrences (.inl v) (ambient Q) = occurrences v Q := by
    simp [ambient,occurrences,List.countP_map,Function.comp_def]
  have h := power_mono _ _ d (max_le (occurrence_le_length Q x) (occurrence_le_length Q y))
  refine ⟨ambient_iff L Q x hx _, by simp [ambient], hv, ?_⟩
  rw [hv, hv, padTaxa_length]
  constructor <;> omega

end SparseBirooted
