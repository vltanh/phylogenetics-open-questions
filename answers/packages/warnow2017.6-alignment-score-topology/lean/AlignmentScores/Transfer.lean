module
public import AlignmentScores.Padding
public import AlignmentScores.JC

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

open Filter
section
variable {n : ℕ}

lemma finite_valid : {t : Tree n | t.valid}.Finite := by
  have len (t : Tree n) : 0 < t.leaves.length := by
    obtain ⟨i,hi⟩ := some_leaf t
    exact List.length_pos_of_mem hi
  have aux (k : ℕ) : {t : Tree n | t.leaves.length ≤ k}.Finite := by
    induction k with
    | zero =>
      refine Set.finite_empty.subset ?_
      intro t ht
      exact (Nat.not_le_of_lt (len t) ht).elim
    | succ k ih =>
      refine ((Set.finite_range Tree.leaf).union (ih.image2 Tree.fork ih)).subset ?_
      rintro (i|⟨l,r⟩) h
      · exact .inl ⟨i,rfl⟩
      · simp only [Set.mem_ofPred_eq,Tree.leaves,List.length_append] at h
        have := len l
        have := len r
        exact .inr ⟨l,show l.leaves.length ≤ k by omega,r,show r.leaves.length ≤ k by omega,rfl⟩
  exact (aux n).subset fun _ ht => (valid_length ht).le

lemma Neutral.pars {A : List (Column n 4)} {m k : ℕ} (h : Neutral A m k)
    (t : Tree n) (ht : t.valid) : alignmentParsimony t A = 0 := by
  obtain ⟨B,p,_,flat⟩ := h
  have h0 : ∀ f ∈ List.replicate m (constCol 2) ++ B, siteParsimony t f = 0 := by
    intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hf
      exact constant_parsimony _ ht _ 2 (fun _ => .inr rfl)
    obtain ⟨x,hx⟩ := flat _ hf
    exact constant_parsimony _ ht _ x hx
  rw [alignmentParsimony,(p.map _).sum_eq]
  exact List.sum_eq_zero (by
    intro s hs
    obtain ⟨f,hf,rfl⟩ := List.exists_of_mem_map hs
    exact h0 f hf)

private lemma jc_perm (t : Tree n) (G H : List (Column n 4)) (perm : G.Perm H) :
    jcNegLogOpt t G = jcNegLogOpt t H := by
  have eq (u : JCParameterTree n) : jcAlignment u G = jcAlignment u H :=
    (perm.map (fun f => (∑ a, jcPartial f u a) / 4)).prod_eq
  simp only [jcNegLogOpt,eq]

private lemma neutral_jc (t : Tree n) (G : List (Column n 4)) (k : ℕ) :
    ∃ c : ℝ, ∀ (m : ℕ) (A : List (Column n 4)), 1 ≤ m → Neutral A m k →
      |jcNegLogOpt t (A ++ G) - m * Real.log 4 -
       (alignmentParsimony t G : ℝ) * Real.log m| ≤ c := by
  obtain ⟨c,_,h⟩ := constant_padding_bound t G 2 k
  refine ⟨c,?_⟩
  intro m A hm neutral
  obtain ⟨B,p,len,flat⟩ := neutral
  have perm : (A ++ G).Perm (List.replicate m (constCol 2) ++ G ++ B) := by
    apply (p.append_right G).trans
    rw [List.append_assoc,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  rw [jc_perm _ _ _ perm]
  exact h m B hm len flat

lemma padding_transfer (t : Tree n) (ht : t.valid) (G : List (Column n 4)) (k : ℕ)
    (wins : UniqueMinTopology t (fun u => alignmentParsimony u G)) :
    ∀ᶠ m : ℕ in atTop, ∀ A : List (Column n 4), Neutral A m k →
      UniqueMinTopology t (fun u => alignmentParsimony u (A ++ G)) ∧
      UniqueMinTopology t (fun u => jcNegLogOpt u (A ++ G)) := by
  obtain ⟨c,hc⟩ := neutral_jc t G k
  have eventually : ∀ᶠ m : ℕ in atTop, ∀ u ∈ {u : Tree n | u.valid},
      ¬sameTopology t u → ∀ A, Neutral A m k →
        jcNegLogOpt t (A ++ G) < jcNegLogOpt u (A ++ G) := by
    apply finite_valid.eventually_all.mpr
    intro u hu
    obtain ⟨b,hb⟩ := neutral_jc u G k
    filter_upwards [eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (c+b)]
      with m hm hl
    intro diff A ha
    have near := (abs_le.mp (hc m A hm ha)).2
    have far := (abs_le.mp (hb m A hm ha)).1
    have small : alignmentParsimony t G < alignmentParsimony u G := Nat.cast_lt.mp (wins u hu diff)
    have more : (alignmentParsimony t G : ℝ)+1 ≤ alignmentParsimony u G := by
      exact_mod_cast (show alignmentParsimony t G+1 ≤ alignmentParsimony u G by omega)
    have order := mul_le_mul_of_nonneg_right more (Real.log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm))
    change c+b < Real.log m at hl
    linarith
  filter_upwards [eventually] with m hm
  intro A h
  refine ⟨?_,fun u hu diff => hm u hu diff A h⟩
  intro u hu diff
  simp only [pars_append,h.pars t ht,h.pars u hu,zero_add]
  exact wins u hu diff
end

end AlignmentScoresProof
