import RstarRobustness.Defs

namespace RstarRobustness

theorem evolve_formula (xs : List Epoch) (u v : ℝ) :
    evolve xs (u, v) = (atten xs * u, v + bias xs * u) := by
  induction xs generalizing u v with
  | nil => simp [evolve, atten, bias]
  | cons a xs ih =>
      rw [evolve, ih]
      simp only [atten, bias]
      apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> ring

theorem bias_append (xs ys : List Epoch) :
    bias (xs ++ ys) = bias xs + atten xs * bias ys := by
  induction xs with
  | nil => simp [bias, atten]
  | cons a xs ih => simp only [List.cons_append, bias, atten, ih]; ring

theorem atten_nonnegative {xs : List Epoch} (h : ∀ a ∈ xs, Valid a) :
    0 ≤ atten xs := by
  induction xs with
  | nil => norm_num [atten]
  | cons a xs ih =>
      exact mul_nonneg (h a (by simp)).1
        (ih (fun b hb => h b (by simp [hb])))

theorem bias_bounds {xs : List Epoch} (h : ∀ a ∈ xs, Valid a) :
    0 ≤ bias xs ∧ bias xs ≤ 1 := by
  induction xs with
  | nil => norm_num [bias]
  | cons a xs ih =>
      obtain ⟨he0, he1, hr0, hr1⟩ := h a (by simp)
      obtain ⟨ht0, ht1⟩ := ih (fun b hb => h b (by simp [hb]))
      have hp0 := mul_nonneg hr0 (show 0 ≤ 1 - a.e by linarith)
      have hp1 := mul_nonneg (show 0 ≤ 1 - a.r by linarith)
        (show 0 ≤ 1 - a.e by linarith)
      have hp2 := mul_nonneg he0 ht0
      have hp3 := mul_nonneg he0 (show 0 ≤ 1 - bias xs by linarith)
      simp only [bias]
      constructor <;> nlinarith

theorem epoch_swap (pre post : List Epoch) (a b : Epoch) :
    bias (pre ++ a :: b :: post) - bias (pre ++ b :: a :: post) =
      atten pre * (1 - a.e) * (1 - b.e) * (a.r - b.r) := by
  rw [bias_append, bias_append]
  simp only [bias]
  ring

theorem adjacent_minimizes (a b : Epoch) (post : List Epoch)
    (ha : Valid a) (hb : Valid b) (hab : a.r ≤ b.r) :
    bias (a :: b :: post) ≤ bias (b :: a :: post) := by
  have h1 : 0 ≤ 1 - a.e := sub_nonneg.mpr ha.2.1
  have h2 : 0 ≤ 1 - b.e := sub_nonneg.mpr hb.2.1
  have hp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) (sub_nonpos.mpr hab)
  have he := epoch_swap [] post a b
  simp only [List.nil_append, atten, one_mul] at he
  linarith

theorem move_min_to_front (a : Epoch) (pre post : List Epoch) (ha : Valid a)
    (hpre : ∀ b ∈ pre, Valid b ∧ a.r ≤ b.r) :
    bias (a :: (pre ++ post)) ≤ bias (pre ++ a :: post) := by
  induction pre with
  | nil => simp
  | cons b pre ih =>
      obtain ⟨hb, hab⟩ := hpre b (by simp)
      have ht := ih (fun z hz => hpre z (by simp [hz]))
      calc
        bias (a :: ((b :: pre) ++ post)) = bias (a :: b :: (pre ++ post)) := rfl
        _ ≤ bias (b :: a :: (pre ++ post)) := adjacent_minimizes a b _ ha hb hab
        _ ≤ bias ((b :: pre) ++ a :: post) := by
          simp only [List.cons_append, bias]
          exact add_le_add_right (mul_le_mul_of_nonneg_left ht hb.1) _

theorem sorted_minimal : ∀ (xs ys : List Epoch),
    xs.Pairwise (fun a b => a.r ≤ b.r) →
    (∀ a ∈ xs, Valid a) → xs.Perm ys → bias xs ≤ bias ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys _ _ hp
      have hy : ys = [] := List.nil_perm.mp hp
      simp [hy]
  | cons a xs ih =>
      intro ys hx hv hp
      have ha : Valid a := hv a (by simp)
      have hm : a ∈ ys := hp.mem_iff.mp (by simp)
      obtain ⟨pre, post, hys⟩ := List.append_of_mem hm
      subst ys
      have htail : xs.Perm (pre ++ post) := (hp.trans List.perm_middle).cons_inv
      obtain ⟨hmin, hsort⟩ := List.pairwise_cons.mp hx
      have hxs : ∀ b ∈ xs, Valid b := fun b hb => hv b (by simp [hb])
      have hi := ih (pre ++ post) hsort hxs htail
      have hpre : ∀ b ∈ pre, Valid b ∧ a.r ≤ b.r := by
        intro b hb
        have hm : b ∈ xs := htail.mem_iff.mpr (List.mem_append.mpr (Or.inl hb))
        exact ⟨hxs b hm, hmin b hm⟩
      calc
        bias (a :: xs) ≤ bias (a :: (pre ++ post)) := by
          simp only [bias]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hi ha.1) _
        _ ≤ bias (pre ++ a :: post) := move_min_to_front a pre post ha hpre

theorem adjacent_maximizes (a b : Epoch) (post : List Epoch)
    (ha : Valid a) (hb : Valid b) (hab : b.r ≤ a.r) :
    bias (b :: a :: post) ≤ bias (a :: b :: post) :=
  adjacent_minimizes b a post hb ha hab

theorem move_max_to_front (a : Epoch) (pre post : List Epoch) (ha : Valid a)
    (hpre : ∀ b ∈ pre, Valid b ∧ b.r ≤ a.r) :
    bias (pre ++ a :: post) ≤ bias (a :: (pre ++ post)) := by
  induction pre with
  | nil => simp
  | cons b pre ih =>
      obtain ⟨hb, hab⟩ := hpre b (by simp)
      have ht := ih (fun z hz => hpre z (by simp [hz]))
      calc
        bias ((b :: pre) ++ a :: post) ≤ bias (b :: a :: (pre ++ post)) := by
          simp only [List.cons_append, bias]
          exact add_le_add_right (mul_le_mul_of_nonneg_left ht hb.1) _
        _ ≤ bias (a :: b :: (pre ++ post)) := adjacent_maximizes a b _ ha hb hab
        _ = bias (a :: ((b :: pre) ++ post)) := rfl

theorem sorted_maximal : ∀ (xs ys : List Epoch),
    xs.Pairwise (fun a b => b.r ≤ a.r) →
    (∀ a ∈ xs, Valid a) → xs.Perm ys → bias ys ≤ bias xs := by
  intro xs
  induction xs with
  | nil =>
      intro ys _ _ hp
      have hy : ys = [] := List.nil_perm.mp hp
      simp [hy]
  | cons a xs ih =>
      intro ys hx hv hp
      have ha : Valid a := hv a (by simp)
      have hm : a ∈ ys := hp.mem_iff.mp (by simp)
      obtain ⟨pre, post, hys⟩ := List.append_of_mem hm
      subst ys
      have htail : xs.Perm (pre ++ post) := (hp.trans List.perm_middle).cons_inv
      obtain ⟨hmax, hsort⟩ := List.pairwise_cons.mp hx
      have hxs : ∀ b ∈ xs, Valid b := fun b hb => hv b (by simp [hb])
      have hi := ih (pre ++ post) hsort hxs htail
      have hpre : ∀ b ∈ pre, Valid b ∧ b.r ≤ a.r := by
        intro b hb
        have hm : b ∈ xs := htail.mem_iff.mpr (List.mem_append.mpr (Or.inl hb))
        exact ⟨hxs b hm, hmax b hm⟩
      calc
        bias (pre ++ a :: post) ≤ bias (a :: (pre ++ post)) := move_max_to_front a pre post ha hpre
        _ ≤ bias (a :: xs) := by
          simp only [bias]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hi ha.1) _

end RstarRobustness
