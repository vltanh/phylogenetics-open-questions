module

public import NetworkPrecision.Pending

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

variable {C : Finset X} {a : X} {vs : List (Vertex n)}


lemma con_evolve (N : BinaryNetwork n X) (clock : ℕ → ℝ) (h : xs.length ≤ 2) :
    evolve clock (fun _ => 0) true (Fintype.card X) 0 0 xs = con xs := by
  match xs with
  | [] => exact evolve_short (by simp)
  | [_] => exact evolve_short (by simp)
  | [_,_] => exact evolve_two N.pos (Or.inl rfl) (by norm_num)
  | _::_::_::_ => simp at h

omit [Fintype X] in
lemma con_short (h : xs.length ≤ 1) : con xs = xs := by
  match xs with
  | [] | [_] => rfl
  | _::_::_ => simp at h

omit [DecidableEq X] in
lemma grouped (N : BinaryNetwork n X) (b : Reticulation N → Bool) (v : Vertex n)
    (h : (N.parents v).length = 2) (e : xs.length ≤ 1) :
    let G := groups (switching N b) true v xs
    (G.1.map Prod.fst,G.2.map Prod.fst) =
      if first N b v then (xs,[]) else ([],xs) := by
  have r : draw (switching N b) 2 v v 0 < 1/2 ↔ first N b v := by
    change switching N b (2,v,v,0) < 1/2 ↔ first N b v
    by_cases s : b ⟨v,h⟩ = true <;> norm_num [switching,h,first,s]
  match xs with
  | [] => simp [groups]
  | [x] =>
    simp only [one_div] at r
    by_cases s : first N b v = true <;>
      simp [groups,List.partition_eq_filter_filter,r,s]
  | _::_::_ => simp at e

lemma switch_step (N : BinaryNetwork n X) (b : Reticulation N → Bool)
    (h : (st v).length ≤ out N v) (w : Vertex n) :
    step N (fun _ _ => 0) (switching N b) true st v w =
      if picked N b v w then st w ++ con (st v ++ births N v) else st w := by
  rcases N.cases v with ⟨e,rfl,_⟩|⟨p,e,_⟩|⟨p,q,e,d,f⟩
  · simp [step,e,births_last,picked]
  · have l : (st v ++ births N v).length ≤ 2 := by
      rw [List.length_append]
      have := births_bound N v
      omega
    by_cases j : p = w
    · subst w
      simp [step,e,picked,put,send,con_evolve N _ l]
    · simp [step,e,picked,put,j,Ne.symm j]
  · have i : (N.parents v).length = 2 := by simp [e]
    have t : (st v).length ≤ 1 := by omega
    have g := grouped N b v i t
    have l := congrArg Prod.fst g
    have r := congrArg Prod.snd g
    simp only [step,e,births_two i,List.append_nil,con_short t]
    by_cases j : first N b v = true
    · simp only [j,ite_true] at l r
      simp only [l,r,singleton_send _ t,singleton_send [] (by simp),picked,j,ite_true,e]
      by_cases m : w = p
      · subst w
        simp [put,d]
      · simp [put,m,Ne.symm m]
    · simp only [j,Bool.false_eq_true,ite_false] at l r
      simp only [l,r,singleton_send _ t,singleton_send [] (by simp),picked,j,Bool.false_eq_true,ite_false,e]
      by_cases m : w = q
      · subst w
        simp [put,d.symm]
      · simp [put,m,Ne.symm m]

lemma switch_done (r : Waiting N b vs st) (h : invariant N vs st)
    (s : List.Pairwise (· < ·) vs) :
    let st' := vs.foldl (step N (fun _ _ => 0) (switching N b) true) st
    Waiting N b [] st' ∧ invariant N [] st' := by
  induction vs generalizing st with
  | nil => exact ⟨r,h⟩
  | cons v vs ih =>
    obtain ⟨s₁,s₂⟩ := List.pairwise_cons.mp s
    have d : v ∉ vs := fun m => lt_irrefl _ (s₁ v m)
    have j (w) (u : picked N b w v) : w ∉ v::vs := by
      intro m
      have y := pick_older u
      rcases List.mem_cons.mp m with rfl|m
      · exact lt_irrefl _ y
      · exact (not_lt.mpr (s₁ _ m).le) y
    have t : (st v).length ≤ out N v := by have := h v;omega
    have k := condense r j t
    have l : (con (st v ++ births N v)).length ≤ 1 := by
      have z : solid (st v ++ births N v) :=
        fun x m => (List.mem_append.mp m).elim (r.valid v x) (solid_births N v x)
      exact (con_info z (by rw [List.length_append];have := births_bound N v;omega)).1
    exact ih (forward_waiting d r k (switch_step N b t))
      (forward_limit h l (switch_step N b t)) s₂

/-- `lem:display` A switched simulation records exactly the nonempty descendant sets. -/
theorem Proof.switching_display (N : BinaryNetwork n X) (b : Reticulation N → Bool) :
    switchTree N b = display N b := by
  have r : Waiting N b (order n) (fun _ => []) := by
    constructor
    · intro v; simp [solid]
    · intro v a; simp [pack,prior,order]
    · intro v C; simp [store,prior,order]
  obtain ⟨r',h⟩ := switch_done r (by simp [invariant,out]) (List.pairwise_ofFn.mpr fun _ _ t => t)
  let st := (order n).foldl (step N (fun _ _ => 0) (switching N b) true) (fun _ => [])
  have t : (st (Fin.last n)).length ≤ out N (Fin.last n) := by
    simpa [owes] using h (Fin.last n)
  have k := condense r' (fun _ _ => by simp) t
  rw [births_last,List.append_nil] at k
  have l : (st (Fin.last n)).length ≤ 2 := t.trans
    (by have := N.fan (Fin.last n);rw [ite_eq_left rfl] at this;exact this.2.le)
  have z : (con (st (Fin.last n))).length ≤ 1 := (con_info (r'.valid _) l).1
  rw [switch,emit,ancestry,finish,← root_history N b]
  simp only [ite_true]
  rw [con_evolve N _ l]
  ext C
  have e := k.nodes C
  rw [← e]
  change C ∈ List.foldl (fun seen branch => seen ∪ branch.clades) ∅ (con (st (Fin.last n))) ↔ store (con (st (Fin.last n))) C
  generalize con (st (Fin.last n)) = ys at z ⊢
  match ys with
  | [] => simp [store]
  | [x] => simp [store]
  | _::_::_ => simp at z

end
end NetworkPrecision
