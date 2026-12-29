module
public import AlignmentScores.JCConstant

@[expose] public noncomputable section
namespace AlignmentScoresProof.JC
open AlignmentScores Finset

variable {n : ℕ} {u : JCParameterTree n} {p d : ℝ} {x : Fin 4} {f : Column n 4}

lemma child_le (t : Tree n) (a b : Fin 4) (f : Column n 4) :
    childCost f t a ≤ pare f t b + change b a :=
  Nat.sInf_le ⟨b,rfl⟩

lemma up_transition (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) (h : p ≤ d) (a b : Fin 4) :
    jcTransition p a b ≤ d ^ change b a := by
  by_cases he : b = a
  · simp [jcTransition,change,he,hp.1]
  · simpa [jcTransition,change,he,Ne.symm he] using h

lemma up_branch (hp : p ∈ Set.Icc 0 (1/4 : ℝ)) (hu : u.valid)
    (hd : d ∈ Set.Icc 0 1) (h : p ≤ d) (a : Fin 4)
    (ih : ∀ b, jcPartial f u b ≤ 4^edges u.topology * d ^ pare f u.topology b) :
    branch p (jcPartial f u) a ≤ 4^(edges u.topology + 1) * d ^ childCost f u.topology a := by
  have hh (b : Fin 4) : jcTransition p a b * jcPartial f u b ≤
      4^edges u.topology * d ^ childCost f u.topology a := by
    apply (mul_le_mul (up_transition hp h a b) (ih b) (partial_nn hu _ _) (pow_nonneg hd.1 _)).trans
    rw [mul_left_comm,← pow_add,add_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.1 hd.2 (child_le _ _ b _))
      (by positivity)
  unfold branch
  apply (sum_le_sum fun b _ => hh b).trans
  simp [pow_succ]
  ring_nf
  exact le_rfl

lemma up_partial (hu : u.valid) (hd : d ∈ Set.Icc 0 1) (h : 1 - mass x u ≤ d)
    (f : Column n 4) (a : Fin 4) :
    jcPartial f u a ≤ 4 ^ edges u.topology * d ^ pare f u.topology a := by
  induction u generalizing a with
  | leaf i =>
    simp [jcPartial,JCParameterTree.topology,edges,pare]
    split
    · simp
    · exact pow_nonneg hd.1 _
  | fork l pl r pr ihl ihr =>
    obtain ⟨hl,hr,hpl,hpr⟩ := mass_controls x hu
    have hleft := up_branch hu.1 hu.2.2.1 hd (hpl.trans h) a
      (ihl hu.2.2.1 (by linarith))
    have hright := up_branch hu.2.1 hu.2.2.2 hd (hpr.trans h) a
      (ihr hu.2.2.2 (by linarith))
    apply (mul_le_mul hleft hright (branch_nn hu.2.1 (partial_nn hu.2.2.2 _) _)
      ((branch_nn hu.1 (partial_nn hu.2.2.1 _) _).trans hleft)).trans
    simp only [JCParameterTree.topology,edges,pare,pow_add,childCost,change]
    exact le_of_eq (by ring)

lemma up_site (hu : u.valid) (hd : d ∈ Set.Icc 0 1) (h : 1 - mass x u ≤ d)
    (f : Column n 4) :
    site u f ≤ 4^edges u.topology * d ^ siteParsimony u.topology f := by
  have hh (a : Fin 4) : jcPartial f u a ≤ 4^edges u.topology * d ^ siteParsimony u.topology f := by
    apply (up_partial hu hd h f a).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.1 hd.2 (Nat.sInf_le ⟨a,rfl⟩))
      (by positivity)
  unfold site
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply (sum_le_sum fun a _ => hh a).trans
  simp [mul_comm]

lemma alignment_nn (hu : u.valid) (G : List (Column n 4)) : 0 ≤ jcAlignment u G := by
  induction G with
  | nil => simp [jcAlignment]
  | cons f G ih => exact mul_nonneg (site_nn hu f) ih

lemma up_signal (hu : u.valid) (hd : d ∈ Set.Icc 0 1) (h : 1 - mass x u ≤ d)
    (G : List (Column n 4)) :
    jcAlignment u G ≤ (4^edges u.topology)^G.length * d ^ alignmentParsimony u.topology G := by
  induction G with
  | nil => simp [jcAlignment,alignmentParsimony]
  | cons f G ih =>
    apply (mul_le_mul (up_site hu hd h f) ih (alignment_nn hu G)
      ((site_nn hu f).trans (up_site hu hd h f))).trans
    simp only [List.length_cons,pow_succ,alignmentParsimony,List.map_cons,List.sum_cons,pow_add]
    exact le_of_eq (by ring)

lemma alignment_append (u : JCParameterTree n) (G H : List (Column n 4)) :
    jcAlignment u (G ++ H) = jcAlignment u G * jcAlignment u H := by
  simp [jcAlignment]

lemma alignment_replicate (u : JCParameterTree n) (f : Column n 4) (m : ℕ) :
    jcAlignment u (List.replicate m f) = (site u f)^m := by
  simp [jcAlignment,site]

lemma up_total (x : Fin 4) (hu : u.valid) (m : ℕ) (G H : List (Column n 4))
    {k : ℕ} (hk : H.length ≤ k) :
    jcAlignment u (List.replicate m (fun _ => some x) ++ G ++ H) ≤
      ((1/4:ℝ)^m * (mass x u ^ m * (1 - mass x u) ^ alignmentParsimony u.topology G)) *
        ((4 ^ edges u.topology : ℝ) ^ (G.length + k)) := by
  have hd : 1 - mass x u ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (mass_le x hu),
    sub_le_self _ (mass_nn x hu)⟩
  have hh : jcAlignment u H ≤ ((4 ^ edges u.topology : ℝ)^k) := by
    apply (up_signal hu hd le_rfl H).trans
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.1 hd.2)).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk)
  rw [alignment_append,alignment_append,alignment_replicate]
  have hp := pow_nonneg (site_nn hu (fun _ => some x)) m
  have hp' := mul_le_mul_of_nonneg_left (up_signal hu hd le_rfl G) hp
  apply (mul_le_mul hp' hh (alignment_nn hu H)
      ((mul_nonneg hp (alignment_nn hu G)).trans hp')).trans
  change ((mass x u / 4)^m * _) * _ ≤ _
  rw [pow_add,div_pow,div_pow,one_pow]
  exact le_of_eq (by ring)

end AlignmentScoresProof.JC
