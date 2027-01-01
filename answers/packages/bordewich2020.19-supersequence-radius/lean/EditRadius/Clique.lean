module
public import EditRadius.Grant
@[expose] public noncomputable section
namespace EditRadius
open Finset

variable {k l m : ℕ} {V : Finset ℕ} {G : Edges} {f : ℕ → ℕ} {x z : Text}

theorem priced_ext (h : ∀ i < l, x i = z i) (m : ℕ) (S : Finset Row) :
    priced l m x S = priced l m z S := by
  have le {u v : Text} (same : ∀ i < l, u i = v i) (y : Text) : edit l m u y ≤ edit l m v y := by
    obtain ⟨a,ha,eq⟩ := optimal l m v y
    have mb : exactPairs u y a = exactPairs v y a :=
      filter_congr fun p hp => by rw [same _ (ha.bounds hp).1]
    rw [eq,expense,←mb]
    exact edit_le ha _ _
  exact sum_congr rfl fun _ _ => le_antisymm (le h _) (le (fun _ hi => (h _ hi).symm) _)

theorem pairs_mem {i j : ℕ} : (i,j) ∈ pairsOf k ↔ i < j ∧ j < k := by
  simp [pairsOf]; omega

theorem edge_ok (k) (V) (G) (e) (h : e ∈ edgeList k V G) : pairOK (k+1) V e := by
  simp [edgeList] at h
  exact ⟨h.2.1,by omega,h.1.1.2,h.1.2.2⟩

theorem reach_all (h : assignment (k+1) V f) :
    (pairsOf k).card ≤ earned (edgeList k V G) f ↔
    ∀ i j, i < j → j < k → (f i,f j) ∈ G := by
  let A := (edgeList k V G).filter (earns f)
  let B := (pairsOf k).filter fun p => (f p.1,f p.2) ∈ G
  have card : A.card = B.card := by
    apply card_bij (fun e _ => (e.1.1,e.2.1))
    · intro e he
      simp [A,edgeList,earns] at he
      exact mem_filter.mpr ⟨pairs_mem.mpr ⟨he.1.2.1,he.1.1.2.1⟩,by
        simp only [he.2.1,he.2.2]; exact he.1.2.2⟩
    · rintro ⟨⟨i,u⟩,⟨j,v⟩⟩ a ⟨⟨i',u'⟩,⟨j',v'⟩⟩ b c
      simp only [A,mem_filter,earns,Prod.mk.injEq] at a b c ⊢
      grind
    rintro ⟨i,j⟩ hp
    obtain ⟨ij,e⟩ := mem_filter.mp hp
    obtain ⟨lt,t⟩ := pairs_mem.mp ij
    exact ⟨((i,f i),(j,f j)),by simp [A,edgeList,earns,lt,t,lt.trans t,h i (by omega),h j (by omega),e],rfl⟩
  change _ ≤ A.card ↔ _
  rw [card]
  constructor
  · intro le i j a b
    have eq := eq_of_subset_of_card_le (show B ⊆ pairsOf k from filter_subset ..) le
    have mem : (i,j) ∈ B := eq.symm ▸ pairs_mem.mpr ⟨a,b⟩
    exact (mem_filter.mp mem).2
  intro all
  apply card_le_card
  rintro ⟨i,j⟩ m
  exact mem_filter.mpr ⟨m,all _ _ (pairs_mem.mp m).1 (pairs_mem.mp m).2⟩

/-- **Lemma 21** (`lem:reward`). Exact total cost of a choice word. -/
theorem choice_price (G : Edges) (h : assignment (k+1) V f) :
    priced (k+1) (k+1) (choiceText f) (instanceRows k V G) +
      ((k+1)*multiplicity (k+1) (edgeList k V G) + earned (edgeList k V G) f) =
      (instanceRows k V G).card*(k+1) :=
  exact_price (edge_ok k V G) h _ _

/-- **Lemma 22** (`lem:force`). A text meeting the base cost threshold must encode an assignment. -/
theorem force_code
    (h : priced l (k+1) x (instanceRows k V G) +
        (k+1)*multiplicity (k+1) (edgeList k V G) ≤ (instanceRows k V G).card*(k+1)) :
    l = k+1 ∧ ∃ f, assignment (k+1) V f ∧ ∀ i < k+1, x i = choiceText f i :=
  normalize V (edgeList k V G) x (b:=multiplicity (k+1) (edgeList k V G))
    (n:=padding (k+1) (edgeList k V G)) (Nat.lt_succ_self _) (Nat.lt_succ_self _) h

/-- **Theorem C** (`ext:hard`). The cost threshold for matching expense is equivalent to a successful ordered selection. -/
theorem median_reduction (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty) :
    picked k V G ↔ ∃ l x, choiceBudget k V G l x := by
  constructor
  · rintro ⟨f,hf,g⟩
    obtain ⟨v,hv⟩ := hv
    let z := fun i => if i < k then f i else v
    have h : assignment (k+1) V z := by
      intro i _; unfold z; split
      · exact hf _ ‹_›
      exact hv
    have e := (reach_all (G:=G) h).mpr fun i j a b => by simp [z,b,a.trans b,g _ _ a b]
    have c := choice_price G h
    refine ⟨k+1,choiceText z,?_⟩
    unfold choiceBudget
    omega
  rintro ⟨l,x,c⟩
  unfold choiceBudget at c
  obtain ⟨rfl,f,h,eq⟩ := force_code (k:=k) (l:=l) (x:=x) (G:=G) (V:=V) (by omega)
  rw [priced_ext eq] at c
  have t := choice_price G h
  exact ⟨f,fun _ a => h _ (by omega),(reach_all h).mp (by omega)⟩

/-- **Theorem C** (`ext:hard`). Every median in the matching formulation has the input length and at most that radius. -/
theorem median_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    l = k+1 ∧ ∀ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) ≤ k+1 := by
  obtain ⟨v,hv⟩ := hv
  have h : assignment (k+1) V (fun _ => v) := fun _ _ => hv
  have t := choice_price G h
  have u := opt (k+1) (choiceText (fun _ => v))
  have len := (force_code (k:=k) (l:=l) (x:=x) (G:=G) (V:=V) (by omega)).1
  subst l
  exact ⟨rfl,fun _ _ => diagonal _ _ _⟩

end EditRadius
