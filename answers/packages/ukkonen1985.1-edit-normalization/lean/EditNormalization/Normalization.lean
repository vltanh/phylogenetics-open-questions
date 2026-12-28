module

public import EditNormalization.Basic

@[expose] public section

namespace EditNormalization
variable {α : Type*} {w : Costs} {τ : α → α → ℝ}

namespace Basic

theorem restricted {x y : List α} {c : ℝ} (h : Basic w x y c) :
    Restricted w τ x y c := by
  induction h with
  | nil => exact .nil
  | keep a h ih => exact .keep a ih
  | sub a b h ih => exact .sub a b ih
  | del a h ih => exact .del a ih
  | ins b h ih => exact .ins b ih

theorem exists_alignment (x y : List α) : ∃ c, Basic w x y c := by
  induction x with
  | nil =>
      induction y with
      | nil => exact ⟨0, .nil⟩
      | cons a y ih =>
          obtain ⟨c, h⟩ := ih
          exact ⟨w.insertion + c, .ins a h⟩
  | cons a x ih =>
      obtain ⟨c, h⟩ := ih
      exact ⟨w.deletion + c, .del a h⟩

/-- Two substitutions or one deletion and one insertion remove a swap. -/
theorem remove_swap (a b : α) {t : ℝ} (ht : swapThreshold w ≤ t) :
    ∃ c, Basic w [a,b] [b,a] c ∧ c ≤ t := by
  rcases min_le_iff.mp ht with hs | hi
  · refine ⟨w.substitution + (w.substitution + 0), .sub a b (.sub b a .nil), ?_⟩
    linarith
  · refine ⟨w.deletion + (w.insertion + 0), .del a (.keep b (.ins a .nil)), ?_⟩
    linarith

end Basic

/-- Dominated swaps permit replacement of every individual arbitrary-context step. -/
theorem step_normalizes (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Step w τ x y c) :
    ∃ d, Basic w x y d ∧ d ≤ c := by
  cases h with
  | sub l r a b =>
      refine ⟨w.substitution, ?_, le_rfl⟩
      simpa using (Basic.sub a b (Basic.refl r)).prepend l
  | del l r a =>
      refine ⟨w.deletion, ?_, le_rfl⟩
      simpa using (Basic.del a (Basic.refl r)).prepend l
  | ins l r b =>
      refine ⟨w.insertion, ?_, le_rfl⟩
      simpa using (Basic.ins b (Basic.refl r)).prepend l
  | swap l r a b hab =>
      obtain ⟨d, hd, hdc⟩ := Basic.remove_swap a b (hτ a b hab)
      exact ⟨d, by simpa using hd.context l r, hdc⟩

/-- Constructive normalization, for all finite scripts and arbitrary source/target lengths. -/
theorem script_normalizes (hw : w.Nonnegative)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Script w τ x y c) :
    ∃ d, Basic w x y d ∧ d ≤ c := by
  induction h with
  | refl x => exact ⟨0, .refl x, le_rfl⟩
  | cons hstep hscript ih =>
      obtain ⟨a, ha, hac⟩ := step_normalizes hτ hstep
      obtain ⟨b, hb, hbc⟩ := ih
      obtain ⟨d, hd, hdc⟩ := Basic.compose hw ha hb
      exact ⟨d, hd, by linarith⟩

theorem normalizes_of_threshold (hw : w.Nonnegative)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b) : Normalizes w τ := by
  intro x y c hc
  obtain ⟨d, hd, hdc⟩ := script_normalizes hw hτ hc
  exact ⟨d, hd.restricted, hdc⟩

namespace Script

theorem trans {x y z : List α} {a b : ℝ}
    (hxy : Script w τ x y a) (hyz : Script w τ y z b) : Script w τ x z (a + b) := by
  induction hxy with
  | refl x => simpa using hyz
  | cons hstep hscript ih => simpa only [add_assoc] using cons hstep (ih hyz)

theorem prepend (l : List α) {x y : List α} {c : ℝ} (h : Script w τ x y c) :
    Script w τ (l ++ x) (l ++ y) c := by
  induction h with
  | refl x => exact .refl _
  | cons hstep hscript ih =>
      refine .cons ?_ ih
      cases hstep with
      | sub k r a b => simpa only [List.append_assoc] using Step.sub (l ++ k) r a b
      | del k r a => simpa only [List.append_assoc] using Step.del (l ++ k) r a
      | ins k r b => simpa only [List.append_assoc] using Step.ins (l ++ k) r b
      | swap k r a b hne =>
          simpa only [List.append_assoc] using Step.swap (l ++ k) r a b hne

theorem step {x y : List α} {c : ℝ} (h : Step w τ x y c) : Script w τ x y c := by
  simpa using Script.cons h (.refl y)

theorem nonnegative (hw : w.Nonnegative) (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Script w τ x y c) : 0 ≤ c := by
  induction h with
  | refl x => exact le_rfl
  | cons hstep hscript ih =>
      apply add_nonneg _ ih
      cases hstep with
      | sub l r a b => exact hw.2.2
      | del l r a => exact hw.2.1
      | ins l r b => exact hw.1
      | swap l r a b hne => exact ht a b hne

end Script

namespace Restricted

theorem script {x y : List α} {c : ℝ} (h : Restricted w τ x y c) :
    Script w τ x y c := by
  induction h with
  | nil => exact .refl []
  | keep a h ih => simpa using ih.prepend [a]
  | @sub a b x y c h ih =>
      exact .cons (Step.sub [] x a b) (by simpa using ih.prepend [b])
  | @del a x y c h ih => exact .cons (Step.del [] x a) ih
  | @ins b x y c h ih =>
      exact .cons (Step.ins [] x b) (by simpa using ih.prepend [b])
  | @swap a b hab x y c h ih =>
      exact .cons (Step.swap [] x a b hab) (by simpa using ih.prepend [b,a])

theorem nonnegative (hw : w.Nonnegative) (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Restricted w τ x y c) : 0 ≤ c :=
  h.script.nonnegative hw ht

end Restricted
end EditNormalization
