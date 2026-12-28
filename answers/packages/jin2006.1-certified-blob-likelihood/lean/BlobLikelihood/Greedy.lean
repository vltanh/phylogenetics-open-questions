module
public import BlobLikelihood.OrderDefs
public import BlobLikelihood.Main

@[expose] public noncomputable section
namespace BlobLikelihood

theorem stem_formula (f : Message) (a : State) :
    stem f a = f a / 2 + (f 0 + f 1 + f 2 + f 3) / 8 := by
  fin_cases a <;> norm_num [K, stem, Fin.sum_univ_succ] <;> ring

theorem stem_dual (c f : Message) :
    contextScore c (stem f) = contextScore (stem c) f := by
  norm_num [contextScore, stem_formula, Fin.sum_univ_succ]
  ring

theorem ordered_stem {f : Message} (h : Ordered f) : Ordered (stem f) := by
  obtain ⟨a,b,c,d⟩ := h
  simp only [Ordered, stem_formula]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem sharp_stem {f : Message} (h : Sharp f) : Sharp (stem f) := by
  exact ⟨ordered_stem h.1, by rw [stem_formula,stem_formula]; linarith [h.2]⟩

theorem sharp_product {f g : Message} (hf : Ordered f) (hg : Sharp g) :
    Sharp (fun a => f a * g a) := by
  obtain ⟨a,b,c,d⟩ := hf
  obtain ⟨⟨u,v,w,z⟩,e⟩ := hg
  have k : f 1 * g 1 < f 0 * g 0 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left e ((a.trans_le b).trans_le c))
      (mul_le_mul_of_nonneg_right d (by linarith))
  exact ⟨⟨mul_pos a u, mul_le_mul b v u.le (a.trans_le b).le,
    mul_le_mul c w (u.trans_le v).le ((a.trans_le b).trans_le c).le, k.le⟩, k⟩

theorem eval_sharp (t : Scaffold) (s : Plan t) : Sharp (eval t s) := by
  induction t with
  | bud =>
    apply sharp_stem
    cases s <;> norm_num [Sharp, Ordered, jc_gall_values.1, jc_gall_values.2]
  | fork l r hl hr =>
    rw [eval]
    exact sharp_stem (sharp_product (hl s.1).1 (hr s.2))

theorem local_preference (c : Message) (hc : Ordered c) :
    contextScore c (weightedGall false) ≤ contextScore c (weightedGall true) ∧
    (c 1 < c 0 → contextScore c (weightedGall false) < contextScore c (weightedGall true)) := by
  obtain ⟨a,b,d,e⟩ := hc
  norm_num [contextScore, Fin.sum_univ_succ, jc_gall_values.1, jc_gall_values.2]
  constructor
  · linarith
  · intro h
    linarith

lemma left_score (c f g : Message) :
    contextScore c (stem (fun a => f a * g a)) =
      contextScore (fun a => stem c a * g a) f := by
  rw [stem_dual]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma right_score (c f g : Message) :
    contextScore c (stem (fun a => f a * g a)) =
      contextScore (fun a => stem c a * f a) g := by
  rw [stem_dual]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem transfer_context (t : Scaffold) (s : Plan t) (c : Message) (hc : Ordered c) :
    contextScore c (eval t s) ≤ contextScore c (eval t (transferPlan t)) ∧
    (contextScore c (eval t s) = contextScore c (eval t (transferPlan t)) →
      s = transferPlan t ∨ (t = .bud ∧ c 0 = c 1)) := by
  induction t generalizing c with
  | bud =>
    have h := local_preference (stem c) (ordered_stem hc)
    cases s
    · simp only [transferPlan, eval, stem_dual]
      refine ⟨h.1, fun heq => Or.inr ⟨trivial, ?_⟩⟩
      exact le_antisymm (le_of_not_gt fun hn =>
        (h.2 (sharp_stem ⟨hc,hn⟩).2).ne heq) hc.2.2.2
    · exact ⟨le_rfl, fun _ => Or.inl rfl⟩
  | fork l r hl hr =>
    obtain ⟨p,q⟩ := s
    have a := sharp_product (ordered_stem hc) (eval_sharp r q)
    have b := sharp_product (ordered_stem hc) (eval_sharp l (transferPlan l))
    obtain ⟨h1,h2⟩ := hl p _ a.1
    obtain ⟨h3,h4⟩ := hr q _ b.1
    rw [← left_score, ← left_score] at h1 h2
    rw [← right_score, ← right_score] at h3 h4
    simp only [eval, transferPlan]
    refine ⟨h1.trans h3, fun h => Or.inl ?_⟩
    have hp := (h2 (le_antisymm h1 (h3.trans_eq h.symm))).resolve_right
      (fun e => a.2.ne e.2.symm)
    have hq := (h4 (le_antisymm h3 (h.symm.trans_le h1))).resolve_right
      (fun e => b.2.ne e.2.symm)
    rw [hp,hq]

theorem transfer_optimal (t : Scaffold) :
    best t = mean (eval t (transferPlan t)) ∧
    ∀ s : Plan t, mean (eval t s) = best t → t ≠ .bud → s = transferPlan t := by
  have h (s : Plan t) := transfer_context t s (fun _ => 1)
    (by norm_num [Ordered])
  simp only [contextScore, one_mul] at h
  have he : best t = mean (eval t (transferPlan t)) := by
    apply le_antisymm _ (le_finiteMax (fun s : Plan t => mean (eval t s)) (transferPlan t))
    apply finiteMax_le
    intro s
    exact div_le_div_of_nonneg_right (h s).1 (by norm_num)
  refine ⟨he, fun s hs ht => ?_⟩
  rw [he] at hs
  exact ((h s).2 ((div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp hs)).resolve_right
    (fun e => ht e.1)

end BlobLikelihood
