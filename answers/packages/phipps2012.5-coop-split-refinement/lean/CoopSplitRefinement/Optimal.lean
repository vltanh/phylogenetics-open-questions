module

public import CoopSplitRefinement.Paths

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

variable {bits : ℕ → Finset (Fin m)}

def clearStep (bits : ℕ → Finset (Fin m)) (x y z : ℕ) (tags : Finset (Fin m)) : Prop :=
  tags ⊆ xorLabels (bits x) (bits z) ∧
  Disjoint tags (xorLabels (bits y) (bits z))

instance : Decidable (clearStep bits x y z tags) := by unfold clearStep; infer_instance

lemma xor_join (e : tags = xorLabels (bits x) (bits y))
    (d : Disjoint tags (xorLabels (bits y) (bits z))) :
    xorLabels (bits x) (bits z) = tags ∪ xorLabels (bits y) (bits z) := by
  subst tags
  ext t
  have h : t ∈ xorLabels (bits x) (bits y) → t ∈ xorLabels (bits y) (bits z) → False :=
    fun a b => disjoint_left.mp d a b
  simp only [xorLabels, mem_union, mem_sdiff] at h ⊢
  tauto

lemma clear_weight (w : Fin m → ℝ≥0) (hb : compatible G bits)
    (h : LabelStep G x y tags) (d : clearStep bits x y z tags) :
    hamming w bits x z = (∑ t ∈ tags, w t) + hamming w bits y z := by
  unfold hamming
  rw [xor_join (hb.eq h) d.2, sum_union d.2]

lemma clear_decrease (hb : compatible G bits) (h : LabelStep G x y tags)
    (d : clearStep bits x y z tags) (hne : tags.Nonempty) :
    (xorLabels (bits y) (bits z)).card < (xorLabels (bits x) (bits z)).card := by
  rw [xor_join (hb.eq h) d.2, card_union_of_disjoint d.2]
  exact Nat.lt_add_of_pos_left hne.card_pos

lemma repeat_cost (w : Fin m → ℝ≥0) (hb : compatible G bits)
    (h : LabelStep G x y tags) (hs : s ∈ tags) (hz : s ∈ xorLabels (bits y) (bits z)) :
    hamming w bits x z + 2 * w s ≤ (∑ t ∈ tags, w t) + hamming w bits y z := by
  rw [hb.eq h] at hs ⊢
  change _ ≤ hamming w bits x y + _
  have R : 2 * w s = ∑ i : Fin m, if i = s then 2 * w i else 0 := by simp
  rw [R, hamming_sum, hamming_sum, hamming_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hi : i = s
  · subst i
    have hx : ¬gap bits s x z := by
      change gap bits s x y at hs
      change gap bits s y z at hz
      rw [gap_iff] at hs hz ⊢
      simp only [ne_eq, propext_iff] at hs hz ⊢
      tauto
    change gap bits s x y at hs
    change gap bits s y z at hz
    simp [hx, hs, hz, two_mul]
  · simp only [ite_eq_right hi, add_zero, gap_iff]
    by_cases hx : i ∈ bits x <;> by_cases hy : i ∈ bits y <;> by_cases hz : i ∈ bits z <;>
      simp [hx, hy, hz]

lemma exact_step (hw : ∀ s, 0 < w s) (hb : compatible G bits)
    (e : LabelStep G x y tags) (p : PathWeight G w y z a)
    (h : (∑ t ∈ tags, w t) + a = hamming w bits x z) :
    clearStep bits x y z tags ∧ a = hamming w bits y z := by
  have d : Disjoint tags (xorLabels (bits y) (bits z)) := by
    rw [disjoint_left]
    intro i ht hi
    have b := repeat_cost w hb e ht hi
    have b' := Proof.path_lower_bound _ _ _ hb p
    have f : hamming w bits x z + 2 * w i ≤ hamming w bits x z :=
      le_trans b ((add_le_add le_rfl b').trans_eq h)
    exact (not_lt_of_ge f) (lt_add_of_pos_right _ (mul_pos (by norm_num) (hw i)))
  have c : clearStep bits x y z tags := ⟨by rw [xor_join (hb.eq e) d]; exact subset_union_left, d⟩
  rw [clear_weight w hb e c] at h
  exact ⟨c, add_left_cancel h⟩

def advance (G : Graph m) (bits : ℕ → Finset (Fin m)) (keep : Finset ℕ) (x z : ℕ) : Prop :=
  ∃ e ∈ G, e.labels.Nonempty ∧
    ((x = e.tail ∧ e.head ∈ keep ∧ clearStep bits x e.head z e.labels) ∨
     (x = e.head ∧ e.tail ∈ keep ∧ clearStep bits x e.tail z e.labels))

instance {keep : Finset ℕ} : Decidable (advance G bits keep x z) := by
  unfold advance
  infer_instance

lemma advance.step {keep : Finset ℕ} (d : advance G bits keep x z) :
    ∃ y ∈ keep, ∃ S : Finset (Fin m), LabelStep G x y S ∧ S.Nonempty ∧ clearStep bits x y z S := by
  obtain ⟨e, he, hn, ⟨rfl,h,d⟩|⟨rfl,h,d⟩⟩ := d
  · exact ⟨_, h, _, ⟨e, he, rfl, .inl ⟨rfl,rfl⟩⟩, hn, d⟩
  · exact ⟨_, h, _, ⟨e, he, rfl, .inr ⟨rfl,rfl⟩⟩, hn, d⟩

lemma advance.exact_path {keep : Finset ℕ} (w : Fin m → ℝ≥0) (hb : compatible G bits)
    (progress : ∀ v ∈ keep, v ≠ z → advance G bits keep v z) (h : x ∈ keep) :
    PathWeight G w x z (hamming w bits x z) := by
  generalize hn : (xorLabels (bits x) (bits z)).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : x = z
    · subst x
      simpa [hamming, xorLabels] using PathWeight.nil (G := G) (w := w) z
    obtain ⟨v,hv,S,e,ns,d⟩ := (progress x h he).step
    rw [clear_weight w hb e d]
    exact e.path.join (ih _ ((clear_decrease hb e d ns).trans_eq hn) hv rfl)

def sealed (G : Graph m) (bits : ℕ → Finset (Fin m)) (A : Finset ℕ) (z : ℕ) : Prop :=
  ∀ e ∈ G,
    (e.tail ∈ A → clearStep bits e.tail e.head z e.labels → e.head ∈ A) ∧
    (e.head ∈ A → clearStep bits e.head e.tail z e.labels → e.tail ∈ A)

instance {A : Finset ℕ} : Decidable (sealed G bits A z) := by unfold sealed; infer_instance

lemma sealed.blocked {A : Finset ℕ} (hw : ∀ s, 0 < w s) (hb : compatible G bits)
    (hs : sealed G bits A z) (hx : x ∈ A) (hz : z ∉ A) :
    ¬PathWeight G w x z (hamming w bits x z) := by
  intro p
  generalize h : hamming w bits x z = c at p
  induction p with
  | nil => exact hz hx
  | cons e p ih =>
    obtain ⟨d, k⟩ := exact_step hw hb e p h.symm
    apply ih hs _ hz k.symm
    obtain ⟨f, hf, rfl, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
    · exact (hs f hf).1 hx d
    · exact (hs f hf).2 hx d

end

end CoopSplitRefinement
