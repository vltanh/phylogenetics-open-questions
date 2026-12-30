module

public import BiconvexInput.Lists
public import BiconvexInput.Queries

@[expose] public section
namespace BiconvexInput

private lemma avoids {L R : Type*} {E : BiGraph L R} {r : R → ℕ}
    (h : RowConvex E r) {x : L} {a b c : R} (pa : E x a) (pb : E x b) (nc : ¬ E x c) :
    r c < min (r a) (r b) ∨ max (r a) (r b) < r c := by
  have q : ¬ (r a ≤ r c ∧ r c ≤ r b) := fun t => nc (h x a c b t.1 t.2 pa pb)
  have w : ¬ (r b ≤ r c ∧ r c ≤ r a) := fun t => nc (h x b c a t.1 t.2 pb pa)
  omega

theorem cycle_obstruction {L R : Type*} (E : BiGraph L R) (u v w t : L)
    (a b c d : R)
    (x : E u a ∧ E u b ∧ ¬ E u c ∧ ¬ E u d)
    (y : E v b ∧ E v c ∧ ¬ E v d ∧ ¬ E v a)
    (z : E w c ∧ E w d ∧ ¬ E w a ∧ ¬ E w b)
    (s : E t d ∧ E t a ∧ ¬ E t b ∧ ¬ E t c) :
    ¬ Biconvex E := by
  rintro ⟨_,_,_,_,h,_⟩
  have h1 := avoids h x.1 x.2.1 x.2.2.1
  have h2 := avoids h x.1 x.2.1 x.2.2.2
  have h3 := avoids h y.1 y.2.1 y.2.2.1
  have h4 := avoids h y.1 y.2.1 y.2.2.2
  have h5 := avoids h z.1 z.2.1 z.2.2.1
  have h6 := avoids h z.1 z.2.1 z.2.2.2
  have h7 := avoids h s.1 s.2.1 s.2.2.1
  have h8 := avoids h s.1 s.2.1 s.2.2.2
  omega

private lemma different {n : ℕ} (h : 2 ≤ n) (x : Fin n) : ∃ y, y ≠ x := by
  by_cases e : x.val = 0
  · exact ⟨⟨1,by omega⟩,fun eq => by have := congrArg Fin.val eq; dsimp at this; omega⟩
  · exact ⟨⟨0,by omega⟩,fun eq => e (congrArg Fin.val eq.symm)⟩

theorem toggle_not_biconvex {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (k : Fin p × Fin q) : ¬ Biconvex (twinGraph (toggle k)) := by
  obtain ⟨i,j⟩ := k
  obtain ⟨u,hu⟩ := different hp i
  obtain ⟨v,hv⟩ := different hq j
  apply cycle_obstruction _
    (some (u,false)) (some (i,true)) (some (u,true)) (some (i,false))
    (v,false) (j,false) (v,true) (j,true) <;>
    simp [twinGraph,turn,toggle,hu,hv]

private lemma blockRow_inj {p : ℕ} : Function.Injective (@blockRow p) := by
  rintro (_|⟨i,s⟩) (_|⟨j,t⟩) e
  · rfl
  · cases t <;> simp [blockRow] at e <;> omega
  · cases s <;> simp [blockRow] at e <;> omega
  · cases s <;> cases t <;> simp [blockRow,Fin.ext_iff] at e ⊢ <;> omega

private lemma blockCol_inj {q : ℕ} : Function.Injective (@blockCol q) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  cases s <;> cases t <;> simp [blockCol,Fin.ext_iff] at e ⊢ <;> omega

private lemma row_side {p q : ℕ} (x : Option (Twin p)) (y : Twin q) :
    twinGraph (blank p q) x y ↔
      (if y.2 then p ≤ blockRow x else blockRow x ≤ p) := by
  rcases y with ⟨j,t⟩
  rcases x with _|⟨i,s⟩
  · cases t <;> simp [blockRow,twinGraph]
  · cases s <;> cases t <;> simp [blockRow,twinGraph,blank,turn] <;> omega

private lemma col_side {p q : ℕ} (x : Twin p) (y : Twin q) :
    twinGraph (blank p q) (some x) y ↔
      (if x.2 then q ≤ blockCol y else blockCol y < q) := by
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  cases s <;> cases t <;> simp [blockCol,twinGraph,blank,turn]

theorem blank_biconvex (p q : ℕ) : Biconvex (twinGraph (blank p q)) := by
  refine ⟨blockRow,blockCol,blockRow_inj,blockCol_inj,?_,?_⟩
  · rintro (_|x) a b c e f ha hc
    · trivial
    · rw [col_side] at ha hc ⊢
      split_ifs at ha hc ⊢ <;> omega
  · intro y a b c e f ha hc
    rw [row_side] at ha hc ⊢
    split_ifs at ha hc ⊢ <;> omega

theorem toggle_change (p q : ℕ) :
    OneChange (blank p q) (@toggle p q) id := by
  intro i c h
  simp [toggle,blank,show c ≠ i from h]

theorem list_deterministic {p q : ℕ} (D : QueryTree (Fin p × Fin q) Bool)
    (yes : D.eval (blank p q) = true) (no : ∀ i, D.eval (toggle i) = false) :
    p*q ≤ (D.transcript (blank p q)).length := by
  simpa using deterministic_query_bound D (blank p q) toggle id Function.injective_id
    (toggle_change p q) (fun i => by simp [yes,no i])

theorem list_randomized {Seed : Type*} [Fintype Seed] {p q : ℕ}
    (weight : Seed → ℝ) (hw : ∀ s, 0 ≤ weight s) (hsum : ∑ s, weight s = 1)
    (algorithm : Seed → QueryTree (Fin p × Fin q) Bool) (ε : ℝ)
    (yes : error weight algorithm (blank p q) true ≤ ε)
    (no : ∀ i, error weight algorithm (toggle i) false ≤ ε) :
    (1-2*ε) * (p*q : ℕ) ≤ expectedQueries weight algorithm (blank p q) := by
  simpa using randomized_query_bound weight hw hsum algorithm (blank p q) toggle id
    Function.injective_id (toggle_change p q) true (fun _ => false) (by simp) ε yes no

end BiconvexInput
