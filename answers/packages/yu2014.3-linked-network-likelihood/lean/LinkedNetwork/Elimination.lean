module

public import LinkedNetwork.Renaming
public import LinkedNetwork.Harmonic
public import LinkedNetwork.Likelihood

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v : ℕ} {S T : State n}

lemma proposal_place (D : Scheme n b) (f : Place → Prop) (e : Event n b) (S : State n) :
    (event D f e S).place = S.place := by
  rcases e with _ | (⟨i,j⟩ | (⟨i,g⟩ | ⟨i,a⟩))
  · rfl
  all_goals simp only [event]; split <;> rfl

lemma agree.limit (h : agree S T) (D : Scheme n b) (Y : Data n) :
    infinity D Y S = infinity D Y T := by
  have e : ∀ k, steps (root D) k (lower Y) S = steps (root D) k (lower Y) T := by
    intro k
    induction k generalizing S T with
    | zero =>
      have z : unfinished S ↔ unfinished T := by simp only [unfinished,h.2.1]
      by_cases g : unfinished T <;> simp [steps,lower,observed,z,g,h.2.2.1]
    | succ k ih =>
      simp only [steps, root, jump, draw]
      congr 1
      exact sum_congr rfl fun a _ => congrArg (rate D a * ·) (ih (h.event _ _ _))
  unfold infinity
  rw [funext e]

lemma table_solves (D : Scheme n b) (p : Fin n → Place) (Y : Data n) :
    solve D p Y (table D p Y) := by
  obtain ⟨_,c,g⟩ := (Proof.harmonic D Y _).mp rfl
  refine ⟨?_, fun q h => g _ h⟩
  funext q
  refine Eq.trans ?_ (congrFun c (decode p q))
  unfold table draw root jump transition
  congr 1
  apply sum_congr rfl
  intro e _
  congr 1
  have h := (agree_decode (event D (fun _ => True) e (decode p q))).limit D Y
  rw [proposal_place] at h
  exact h.symm

lemma mark_exists (D : Scheme n b) (p : Fin n → Place) (q : Record n)
    (h : unfinished (decode p q)) :
    ∃ e, 0 < rate D e ∧ (openTokens (transition D p e q)).card < (openTokens q).card := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := (Proof.representatives D (decode p q) i).2.exists
  let e := mark b j 0
  have hz : 0 < rate D e := div_pos D.positive (by norm_num : (0:ℝ) < 4)
  have h' : openTokens (transition D p e q) ⊆ openTokens q := by
    intro k hk
    have g : (event D (fun _ => True) e (decode p q)).live k = true := (mem_filter.mp hk).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases t : q.2.1 k with
    | true => rfl
    | false =>
      have u := (Proof.final_base D (decode p q) (fun _ => True) e k t).1
      exact (Bool.false_ne_true (u.symm.trans g)).elim
  refine ⟨e,hz,card_lt_card ((ssubset_iff_of_subset h').mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩)⟩
  intro u
  have g : (event D (fun _ => True) e (decode p q)).live i = true := (mem_filter.mp u).2
  have t := mark_clears hj 0
  simp only [e] at g
  simp [liveBit,g] at t

lemma finite_max (D : Scheme n b) (p : Fin n → Place) (F : Record n → ℝ)
    (h : draw (rate D) (transition D p) F = F) :
    ∃ q, ¬unfinished (decode p q) ∧ ∀ y, F y ≤ F q := by
  obtain ⟨t,_,ht⟩ := exists_max_image univ F ⟨(id,(fun _ => false),fun _ => 0),mem_univ _⟩
  let A := univ.filter fun q => F q = F t
  have ha : A.Nonempty := ⟨t,by simp [A]⟩
  obtain ⟨q,hq,hm⟩ := exists_min_image A (fun q => (openTokens q).card) ha
  have m := (mem_filter.mp hq).2
  have g := fun y => (ht y (mem_univ y)).trans_eq m.symm
  refine ⟨q,?_,g⟩
  intro u
  obtain ⟨e,he,hr⟩ := mark_exists D p q u
  have y : F (transition D p e q) < F q := by
    refine lt_of_le_of_ne (g _) (fun z => ?_)
    exact (not_le_of_gt hr) (hm _ (mem_filter.mpr ⟨mem_univ _,z.trans m⟩))
  have a := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (g (transition D p i q)) (rate_nonneg D i))
    ⟨e,mem_univ _,mul_lt_mul_of_pos_left y he⟩
  rw [← Finset.sum_mul,mul_comm (∑ i, rate D i)] at a
  have pos : draw (rate D) (transition D p) F q < F q :=
    (div_lt_iff₀ (clock_pos D)).mpr a
  rw [h] at pos
  exact (lt_irrefl _ pos)

lemma finite_le {D : Scheme n b} {p : Fin n → Place} {Y : Data n} {V W : Record n → ℝ}
    (hv : solve D p Y V) (hw : solve D p Y W) (q : Record n) : V q ≤ W q := by
  have h : draw (rate D) (transition D p) (fun x => V x - W x) = (fun x => V x - W x) := by
    funext z
    simp only [draw,mul_sub,sum_sub_distrib,sub_div]
    exact congrArg₂ (·-·) (congrFun hv.1 z) (congrFun hw.1 z)
  obtain ⟨u,hu,e⟩ := finite_max D p _ h
  have g := e q
  rw [hv.2 u hu,hw.2 u hu,sub_self] at g
  exact sub_nonpos.mp g

/-- `thm:records` The finite linear system has a unique real solution and recovers every ancestral score. -/
theorem Proof.records {n b : ℕ} (D : Scheme n b) (p : Fin n → Place) (Y : Data n) :
    (∀ V, solve D p Y V ↔ V = table D p Y) ∧
    ∀ S, S.place = p → table D p Y (encode S) = infinity D Y S := by
  have h := table_solves D p Y
  constructor
  · intro V
    exact ⟨fun e => funext fun q => le_antisymm (finite_le e h q) (finite_le h e q),
      fun g => g.symm ▸ h⟩
  · rintro S rfl
    exact ((agree_decode S).limit D Y).symm

/-- `cor:exactroot` Exact ancestral elimination leaves only the finite-edge error budget. -/
theorem Proof.elimination {n b v : ℕ} (N : Network n v) (w : Settings n b v) (Y : Data n)
    (m : ℕ) :
    |likelihood N w Y - exactRootScore m (plan N w) w.dna Y (start N)| ≤ budget m (plan N w) := by
  have h := Proof.compose (plan_sound N w) (Proof.ancestral w.dna Y 0).1
    (G := infinity w.dna Y) (d := 0) (by simp) m
  simpa only [likelihood,exactRootScore,add_zero] using h.2.2 (start N)

end
end LinkedNetwork
