module

public import TraceCut.GridScore

@[expose] public section
namespace TraceCut

noncomputable section

open Finset

open Relation

variable {n : ℕ} {T : Ranks n} {t : ℕ} {u v : Cell n} {ext : Bool}

theorem GridComp.same (f : GridFront T t u) : GridComp T t u u :=
  ⟨f,f,.refl⟩

theorem GridComp.link (f : GridFront T t u) (g : GridFront T t v)
    (e : gridAdj u v) : GridComp T t u v :=
  ⟨f,g,.single ⟨f,g,e⟩⟩

theorem lead_frontier (i : Fin n) (live : t ≤ T (.a i)) : GridFront T t (.a i) := by
  refine ⟨live,?_⟩
  intro u
  cases u <;> simp [gridNext]

theorem first_neighbors (early : ∀ v, Guard v → t ≤ T v)
    (f : GridFront T t u) (i : Fin n) :
    ¬ gridAdj u (.a i) ∧ ¬ gridAdj (.a i) u := by
  cases u <;> simp [gridAdj]
  case b k =>
    exact (not_lt_of_ge (early (.j k) (by simp [Guard,turnCell,startCell]))) (f.2 (.j k) rfl)

theorem lead_isolated (early : ∀ v, Guard v → t ≤ T v)
    (i : Fin n) (e : GridComp T t u (.a i)) : u = .a i := by
  rcases e.2.2.cases_tail with eq|⟨y,_,f⟩
  · exact eq.symm
  exact False.elim ((first_neighbors early f.1 i).1 f.2.2)

theorem lead_alone (early : ∀ v, Guard v → t ≤ T v)
    (i : Fin n) (e : GridComp T t (.a i) u) : u = .a i := by
  rcases e.2.2.cases_head with eq|⟨y,f,_⟩
  · exact eq.symm
  exact False.elim ((first_neighbors early f.2.1 i).2 f.2.2)

theorem no_member_j (early : ∀ v, Guard v → t ≤ T v)
    (i : Fin n) : ¬GridMember ext T t u (.j i) := by
  rintro (f|⟨_,_,z,f,p⟩)
  · exact (not_lt_of_ge (early (.y i) (by simp [Guard,turnCell,startCell]))) (f.2.1.2 (.y i) rfl)
  cases z <;> simp [gridAdj] at p
  exact (not_lt_of_ge (early .c (by simp [Guard,turnCell,startCell]))) (f.2.1.2 .c trivial)

theorem no_lead_incoming (early : ∀ v, Guard v → t ≤ T v)
    (i : Fin n) : ¬ GridArc ext T t u (.a i) := by
  rintro ⟨x,y,l,r,p⟩
  rcases r with r|⟨_,_,z,k,w⟩
  · rw [lead_alone early i r] at p
    cases x <;> simp [gridNext] at p
  rw [lead_alone early i k] at w
  cases y <;> simp [gridAdj] at w
  cases x <;> simp [gridNext] at p
  exact no_member_j early _ l

theorem lead_unreachable {n : ℕ} {T : Ranks n} {t : ℕ} (ext : Bool)
    (early : ∀ v, Guard v → t ≤ T v) (i : Fin n) (u : Cell n)
    (h : GridReach ext T t u (.a i)) : u = .a i := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rfl
  | head e _ ih =>
    subst_vars
    rcases e with e|e
    · exact lead_isolated early i e
    exact False.elim (no_lead_incoming early i e)

theorem hub_connected (early : ∀ v, Guard v → t ≤ T v)
    (f : GridFront T t u) (h : ¬startCell u) : GridComp T t u .c := by
  have gc : GridFront T t .c := by
    refine ⟨early .c (by simp [Guard,turnCell,startCell]),?_⟩
    intro v
    cases v <;> simp [gridNext]
  cases u
  · exact False.elim (h trivial)
  · exact GridComp.link f gc trivial
  · rename_i i
    exact False.elim ((not_lt_of_ge (early (.h i) (by simp [Guard,turnCell,startCell]))) (f.2 (.h i) rfl))
  · exact GridComp.link f gc trivial
  · rename_i i
    exact False.elim ((not_lt_of_ge (early (.y i) (by simp [Guard,turnCell,startCell]))) (f.2 (.y i) rfl))
  · rename_i i
    exact False.elim ((not_lt_of_ge (early (.j i) (by simp [Guard,turnCell,startCell]))) (f.2 (.j i) rfl))
  · exact GridComp.same gc
  exact False.elim ((not_lt_of_ge gc.1) (f.2 .c trivial))

theorem grid_sources {n : ℕ} {T : Ranks n} {t : ℕ} (ext : Bool)
    (early : ∀ v, Guard v → t ≤ T v) (i : Fin n) (live : t ≤ T (.a i))
    (u : Cell n) : GridSource ext T t u ↔ startCell u ∧ t ≤ T u := by
  constructor
  · intro F
    refine ⟨?_,F.1.1⟩
    by_contra nh
    have e : GridArc ext T t (.a i) u :=
      ⟨.a i,.h i, .inl (GridComp.same (lead_frontier i live)),
        .inr ⟨rfl,early (.h i) (by simp [Guard,turnCell,startCell]), .c, hub_connected early F.1 nh,trivial⟩,rfl⟩
    have k := lead_unreachable ext early i u (F.2 _ (.single (.inr e)))
    subst u
    exact nh trivial
  rintro ⟨g,f⟩
  cases u <;> simp [startCell] at g
  rename_i j
  refine ⟨lead_frontier j f,?_⟩
  intro v e
  rw [lead_unreachable ext early j v e]
  exact .refl

theorem forced_prefix {n : ℕ} {T : Ranks n} (ext : Bool) (src : GridSourced ext T)
    (i : Fin n) (v : Cell n) (h : ¬startCell v) : T (.a i) < T v := by
  classical
  let P := fun q => ∃ v, ¬startCell v ∧ T v = q
  have yes : ∃ q, P q := ⟨_,v,h,rfl⟩
  let t := Nat.find yes
  have early (z) (g : ¬startCell z) : t ≤ T z :=
    Nat.find_min' yes ⟨z,g,rfl⟩
  by_contra! k
  obtain ⟨u,f,e⟩ := Nat.find_spec yes
  have w := src.2 u
  rw [e] at w
  exact f ((grid_sources ext (fun x z => early x z.1) i (le_trans (early v h) k) u).mp w).1

theorem price_no_cross {n : ℕ} (p w : ℕ) (T : Ranks n)
    (h : ∀ i j, gridCross T i j = 0) : gridScore p w T ≤ 4*n*w := by
  have l : (∑ i, gridL T i) ≤ ∑ _ : Fin n, (2 : ℕ) := by
    apply sum_le_sum
    intro i _
    unfold gridL
    split_ifs <;> omega
  have r : (∑ i, gridR T i) ≤ ∑ _ : Fin n, (2 : ℕ) := by
    apply sum_le_sum
    intro i _
    unfold gridR
    split_ifs <;> omega
  simp [gridScore,gridCount,gridStars,h]
  simp at l r
  rw [Nat.mul_comm _ w]
  exact Nat.mul_le_mul_left w (by omega)

theorem forced_score {n : ℕ} (ext : Bool) (p w : ℕ) (T : Ranks n)
    (src : GridSourced ext T) : gridScore p w T ≤ 4*n*w := by
  apply price_no_cross
  intro i j
  simp [gridCross, (forced_prefix ext src i (.b j) (by simp [startCell])).ne]

end

end TraceCut
