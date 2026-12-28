module
public import AlignmentScores.JCUpper

@[expose] public noncomputable section
namespace AlignmentScoresProof.JC
open AlignmentScores Finset

variable {n : ℕ} {p : ℝ} {f : Column n 4}

lemma uniform_valid (hp : p ∈ Set.Icc 0 (1/4:ℝ)) (t : Tree n) : (uniform p t).valid := by
  induction t with
  | leaf => trivial
  | fork l r hl hr => exact ⟨hp,hp,hl,hr⟩

lemma uniform_topology (t : Tree n) (p : ℝ) : (uniform p t).topology = t := by
  induction t <;> simp_all [uniform,JCParameterTree.topology]

lemma child_good (f : Column n 4) (t : Tree n) (a : Fin 4) :
    ∃ b, good f t b ∧ childCost f t a = pare f t b + change b a := by
  have h : {m | ∃ b, m = pare f t b + change b a}.Nonempty := ⟨_,a,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b, childCost f t a = pare f t b + change b a := Nat.sInf_mem h
  by_cases hg : good f t b
  · exact ⟨b,hg,hb⟩
  cases t with
  | fork => exact False.elim (hg trivial)
  | leaf i =>
    change ¬ (f i = none ∨ f i = some b) at hg
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (fun h => hg (.inl h))
    refine ⟨c,.inr hc,le_antisymm (child_le _ _ _ _) ?_⟩
    rw [hb,pare,pare,ite_eq_right hg,ite_eq_left (.inr hc)]
    have := i.isLt
    unfold change
    split <;> omega

lemma root_good (f : Column n 4) (t : Tree n) :
    ∃ a, good f t a ∧ siteParsimony t f = pare f t a := by
  have h : {m | ∃ b, m = pare f t b}.Nonempty := ⟨_,(0 : Fin 4),rfl⟩
  obtain ⟨a,ha⟩ : ∃ a, siteParsimony t f = pare f t a := Nat.sInf_mem h
  by_cases hg : good f t a
  · exact ⟨a,hg,ha⟩
  cases t with
  | fork => exact False.elim (hg trivial)
  | leaf i =>
    change ¬ (f i = none ∨ f i = some a) at hg
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (fun h => hg (.inl h))
    refine ⟨c,.inr hc,le_antisymm (Nat.sInf_le ⟨c,rfl⟩) ?_⟩
    simp [pare,hc]

lemma down_transition (hp : p ∈ Set.Icc 0 (1/4:ℝ)) (a b : Fin 4) :
    (1-3*p)*p ^ change b a ≤ jcTransition p a b := by
  by_cases he : b = a
  · simp [jcTransition,change,he]
  simp only [jcTransition,change,ite_eq_right he,ite_eq_right (Ne.symm he),pow_one]
  exact mul_le_of_le_one_left hp.1 (by linarith [hp.1])

lemma down_branch (hp : p ∈ Set.Icc 0 (1/4:ℝ)) (t : Tree n) (a : Fin 4)
    (ih : ∀ b, good f t b →
      (1-3*p)^edges t * p ^ pare f t b ≤ jcPartial f (uniform p t) b) :
    (1-3*p)^(edges t + 1) * p ^ childCost f t a ≤ branch p (jcPartial f (uniform p t)) a := by
  obtain ⟨b,hb,hcost⟩ := child_good f t a
  unfold branch
  apply le_trans _ (single_le_sum (fun i _ => mul_nonneg (transition_nn hp _ _)
    (partial_nn (uniform_valid hp t) f i)) (mem_univ b))
  have hp' := hp.1
  have hp'' : 0 ≤ 1-3*p := by linarith [hp.2]
  apply le_trans _ (mul_le_mul (down_transition hp a b) (ih b hb) (by positivity)
    (transition_nn hp _ _))
  rw [hcost,pow_add,pow_succ]
  exact le_of_eq (by ring)

lemma down_partial (hp : p ∈ Set.Icc 0 (1/4:ℝ)) (f : Column n 4) (t : Tree n) (a : Fin 4)
    (hg : good f t a) : (1-3*p)^edges t * p ^ pare f t a ≤ jcPartial f (uniform p t) a := by
  induction t generalizing a with
  | leaf i =>
    change f i = none ∨ f i = some a at hg
    simp [pare,edges,uniform,jcPartial,hg]
  | fork l r ihl ihr =>
    have hp' := hp.1
    have hp'' : 0 ≤ 1-3*p := by linarith [hp.2]
    apply le_trans _ (mul_le_mul (down_branch hp l a ihl) (down_branch hp r a ihr)
      (by positivity) (branch_nn hp (partial_nn (uniform_valid hp l) f) a))
    simp only [edges,pow_add,pare,childCost,change]
    exact le_of_eq (by ring)

lemma down_site (hp : p ∈ Set.Icc 0 (1/4:ℝ)) (t : Tree n) (f : Column n 4) :
    (1/4*(1-3*p)^edges t) * p ^ siteParsimony t f ≤ site (uniform p t) f := by
  obtain ⟨a,hg,he⟩ := root_good f t
  rw [site,le_div_iff₀ (by norm_num : (0:ℝ)<4),he]
  apply le_trans _ (single_le_sum (fun i _ => partial_nn (uniform_valid hp t) f i) (mem_univ a))
  apply le_trans _ (down_partial hp f t a hg)
  exact le_of_eq (by ring)

lemma down_signal (hp : p ∈ Set.Icc 0 (1/4:ℝ)) (t : Tree n) (G : List (Column n 4)) :
    (1/4*(1-3*p)^edges t)^G.length * p ^ alignmentParsimony t G ≤ jcAlignment (uniform p t) G := by
  have hp' := hp.1
  have hp'' : 0 ≤ 1-3*p := by linarith [hp.2]
  induction G with
  | nil => simp [alignmentParsimony,jcAlignment]
  | cons f G ih =>
    apply le_trans _ (mul_le_mul (down_site hp t f) ih (by positivity)
      (site_nn (uniform_valid hp t) f))
    simp only [List.length_cons,pow_succ,alignmentParsimony,List.map_cons,List.sum_cons,pow_add]
    exact le_of_eq (by ring)

lemma neutral_site (t : Tree n) (x : Fin 4) (hf : ∀ i, f i = none ∨ f i = some x) :
    siteParsimony t f = 0 := by
  have h : pare f t x = 0 := by
    induction t with
    | leaf i => exact ite_eq_left (hf i)
    | fork l r hl hr =>
      have hh (s : Tree n) (hs : pare f s x = 0) : childCost f s x = 0 :=
        Nat.eq_zero_of_le_zero ((child_le s x x f).trans (by simp [hs,change]))
      change childCost f l x + childCost f r x = 0
      rw [hh _ hl,hh _ hr]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨x,h.symm⟩)

lemma neutral_list (t : Tree n) (H : List (Column n 4))
    (hh : ∀ f ∈ H, ∃ state, ∀ i, f i = none ∨ f i = some state) :
    alignmentParsimony t H = 0 := by
  induction H with
  | nil => rfl
  | cons f H ih =>
    obtain ⟨x,hx⟩ := hh f List.mem_cons_self
    change siteParsimony t f + alignmentParsimony t H = 0
    rw [neutral_site t x hx,ih (fun g hg => hh _ (List.mem_cons_of_mem _ hg))]

lemma down_total (hp : p ∈ Set.Icc 0 (1/4:ℝ)) (t : Tree n) (x : Fin 4)
    (m : ℕ) (G H : List (Column n 4))
    (hh : ∀ f ∈ H, ∃ state, ∀ i, f i = none ∨ f i = some state) :
    (1/4*(1-3*p)^edges t)^(m+G.length+H.length) * p ^ alignmentParsimony t G ≤
    jcAlignment (uniform p t) (List.replicate m (fun _ => some x) ++ G ++ H) := by
  apply le_trans _ (down_signal hp t _)
  have h0 : siteParsimony t (fun _ => some x) = 0 := neutral_site t x (fun _ => .inr rfl)
  have hH := neutral_list t H hh
  simp [alignmentParsimony] at hH
  simp [alignmentParsimony,List.map_replicate,h0,hH,add_assoc]

end AlignmentScoresProof.JC
