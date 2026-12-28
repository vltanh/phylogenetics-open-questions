module

public import WholeGeneML.Coalescent

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {P : Type}

lemma head_length (a : Tree n) (F : Forest n) : (joinFirst a F).length = F.length := by
  induction F with
  | nil => rfl
  | cons _ _ h => simp [joinFirst,h]

lemma head_event (a : Tree n) {F G : Forest n} (h : G ∈ joinFirst a F) :
    G.length = F.length := by
  induction F generalizing G with
  | nil => simp [joinFirst] at h
  | cons b F ih =>
    simp only [joinFirst,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨H,t,rfl⟩
    · rfl
    · simp [ih t]

lemma merger_size (F : Forest n) :
    (mergers F).length = rate F ∧ ∀ G ∈ mergers F, G.length+1 = F.length ∧ 0 < G.length := by
  induction F with
  | nil => simp [mergers,rate]
  | cons a F ih =>
    refine ⟨?_,?_⟩
    · rw [mergers,List.length_append,List.length_map,ih.1,head_length]
      simp [rate,Nat.choose_succ_succ]
    intro G e
    simp only [mergers,List.mem_append,List.mem_map] at e
    rcases e with g | ⟨H,h,rfl⟩
    · have t : 0 < F.length := by cases F <;> simp_all [joinFirst]
      simp [head_event a g,t]
    · exact ⟨congrArg Nat.succ (ih.2 H h).1,Nat.succ_pos _⟩

/-- `lem:merger` Each possible first pair gives a smaller nonempty forest and a strictly lower rate. -/
theorem Proof.merger_count {n : ℕ} (F : Forest n) :
    (mergers F).length = rate F ∧
    ∀ G ∈ mergers F, G.length+1 = F.length ∧ rate G < rate F := by
  refine ⟨(merger_size F).1,fun G h => ?_⟩
  obtain ⟨d,p⟩ := (merger_size F).2 G h
  refine ⟨d,?_⟩
  unfold rate
  rw [←d,Nat.choose_succ_succ,Nat.choose_one_right]
  exact Nat.lt_add_of_pos_left p

/-- `lem:fuel` Extra recursion beyond the maximum number of mergers leaves both integrals unchanged. -/
theorem Proof.integral_depth {n : ℕ} (T : Topology n) (V : Forest n → ℝ)
    (k d : ℕ) (F : Forest n) (h : F.length ≤ k+1) (t : ℝ) :
    finiteEdge V (k+d) F t = finiteEdge V k F t ∧
    ancestral T (k+d) F = ancestral T k F := by
  induction k generalizing F t with
  | zero =>
    have e : rate F = 0 := Nat.choose_eq_zero_of_lt (show F.length < 2 by omega)
    have f : mergers F = [] := List.length_eq_zero_iff.mp ((Proof.merger_count F).1.trans e)
    cases d <;> simp [finiteEdge,ancestral,e,f]
  | succ k ih =>
    have b (G : Forest n) (w : G ∈ mergers F) : G.length ≤ k+1 := by
      have z := ((Proof.merger_count F).2 G w).1
      omega
    have g (u : ℝ) : ((mergers F).map fun G => finiteEdge V (k+d) G u) =
        ((mergers F).map fun G => finiteEdge V k G u) :=
      List.map_congr_left fun G e => (ih G (b G e) u).1
    have a : ((mergers F).map fun G => ancestral T (k+d) G) =
        ((mergers F).map fun G => ancestral T k G) :=
      List.map_congr_left fun G e => (ih G (b G e) t).2
    rw [Nat.succ_add]
    constructor
    · rw [finiteEdge,finiteEdge]; simp only [g]
    · rw [ancestral,ancestral]; simp only [a]

end
end WholeGeneML
