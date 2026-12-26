import Mathlib

set_option autoImplicit false

namespace BreakpointCenterChallenge

/-- none = accept; some [] = reject; otherwise explore children. -/
def run {N : Type*} (step : N → Option (List N)) : ℕ → N → Bool
  | 0, x => (step x).isNone
  | t + 1, x =>
      match step x with
      | none => true
      | some ys => ys.any (run step t)

theorem diff_triangle {E : Type*} [DecidableEq E] (A B C : Finset E) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have h : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro e he
    obtain ⟨ha, hc⟩ := Finset.mem_sdiff.mp he
    by_cases hb : e ∈ B
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hb, hc⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha, hb⟩))
  calc
    (A \ C).card ≤ ((A \ B) ∪ (B \ C)).card := Finset.card_le_card h
    _ ≤ (A \ B).card + (B \ C).card := Finset.card_union_le _ _

theorem branch_count {E : Type*} [DecidableEq E] (R Q A B : Finset E) (d : ℕ)
    (heq : R.card = Q.card) (hQR : (Q \ R).card ≤ 2 * d)
    (hA : A ⊆ Q \ R) (hB : B ⊆ R \ Q) :
    A.card + B.card ≤ 4 * d := by
  have h1 := Finset.card_sdiff_add_card_inter Q R
  have h2 := Finset.card_sdiff_add_card_inter R Q
  rw [Finset.inter_comm R Q] at h2
  have ha := Finset.card_le_card hA
  have hb := Finset.card_le_card hB
  omega

theorem conflict_branch {E : Type*} [DecidableEq E] (S F W : Finset E)
    (hF : F ⊆ W) (hS : ¬ S ⊆ W) :
    ∃ e ∈ S, e ∉ F ∧ e ∉ W := by
  classical
  by_contra h
  apply hS
  intro e he
  by_contra hnw
  have hnf : e ∉ F := fun hf => hnw (hF hf)
  exact h ⟨e, he, hnf, hnw⟩

theorem cycle_branch {E : Type*} [DecidableEq E] (G Z F Q W : Finset E)
    (L : E → Finset E) (hZ : Z ⊆ G) (hF : F ⊆ W)
    (hsub : ∀ z ∈ Z, L z ⊆ G)
    (hdis : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (L z) (L z'))
    (hmiss : ∀ z ∈ Z, ∃ e ∈ L z, e ∉ W)
    (hmore : ((G \ Z) ∩ Q).card < (W ∩ Q).card) :
    (∃ e ∈ W ∩ Q, e ∉ G) ∨
      (∃ z ∈ Z ∩ Q, ∃ e ∈ L z, e ∉ Q ∧ e ∉ F ∧ e ∉ W) := by
  classical
  by_cases hnew : ∃ e ∈ W ∩ Q, e ∉ G
  · exact Or.inl hnew
  right
  by_contra hdel
  have hWQ : W ∩ Q ⊆ G ∩ Q := by
    intro e he
    have hg : e ∈ G := by
      by_contra hng
      exact hnew ⟨e, he, hng⟩
    exact Finset.mem_inter.mpr ⟨hg, (Finset.mem_inter.mp he).2⟩
  have hchoose : ∀ z : ↥(Z ∩ Q), ∃ e : E, e ∈ L z.val ∧ e ∈ (G ∩ Q) \ W := by
    intro z
    have hz : z.val ∈ Z := (Finset.mem_inter.mp z.property).1
    obtain ⟨e, he, hnw⟩ := hmiss z.val hz
    have hnf : e ∉ F := fun hf => hnw (hF hf)
    have hq : e ∈ Q := by
      by_contra hnq
      exact hdel ⟨z.val, z.property, e, he, hnq, hnf, hnw⟩
    exact ⟨e, he, Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨hsub z.val hz he, hq⟩, hnw⟩⟩
  let f : ↥(Z ∩ Q) → ↥((G ∩ Q) \ W) := fun z =>
    ⟨Classical.choose (hchoose z), (Classical.choose_spec (hchoose z)).2⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have ha : (f a).val ∈ L a.val := (Classical.choose_spec (hchoose a)).1
    have hb : (f b).val ∈ L b.val := (Classical.choose_spec (hchoose b)).1
    have heq : (f a).val = (f b).val := congrArg Subtype.val hab
    have hd := hdis a.val (Finset.mem_inter.mp a.property).1
      b.val (Finset.mem_inter.mp b.property).1 hne
    exact (Finset.disjoint_left.mp hd ha) (heq.symm ▸ hb)
  have hinj : (Z ∩ Q).card ≤ ((G ∩ Q) \ W).card :=
    Finset.card_le_card_of_injective hf
  have hZQ : Z ∩ Q ⊆ G ∩ Q := by
    intro e he
    exact Finset.mem_inter.mpr
      ⟨hZ (Finset.mem_inter.mp he).1, (Finset.mem_inter.mp he).2⟩
  have hp1 : (G ∩ Q) \ (Z ∩ Q) = (G \ Z) ∩ Q := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hp2 : (G ∩ Q) \ (W ∩ Q) = (G ∩ Q) \ W := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hpart1 := Finset.card_sdiff_add_card_eq_card hZQ
  have hpart2 := Finset.card_sdiff_add_card_eq_card hWQ
  rw [hp1] at hpart1
  rw [hp2] at hpart2
  omega

theorem search_sound {N X : Type*} (step : N → Option (List N)) (good : X → Prop)
    (haccept : ∀ x, step x = none → ∃ w, good w) :
    ∀ t x, run step t x = true → ∃ w, good w := by
  intro t
  induction t with
  | zero =>
    intro x h
    cases hs : step x with
    | none => exact haccept x hs
    | some ys => simp [run, hs] at h
  | succ t ih =>
    intro x h
    cases hs : step x with
    | none => exact haccept x hs
    | some ys =>
      have hany : ys.any (run step t) = true := by simpa [run, hs] using h
      obtain ⟨y, _, hy⟩ := List.any_eq_true.mp hany
      exact ih y hy

theorem search_complete {N X : Type*} (step : N → Option (List N)) (good : X → Prop)
    (fits : X → N → Prop) (r : N → ℕ)
    (hchild : ∀ x w ys, good w → fits w x → step x = some ys →
      ∃ y ∈ ys, fits w y ∧ r y < r x) :
    ∀ t x w, good w → fits w x → r x ≤ t → run step t x = true := by
  intro t
  induction t with
  | zero =>
    intro x w hw hfit hr
    cases hs : step x with
    | none => simp [run, hs]
    | some ys =>
      obtain ⟨y, _, _, hlt⟩ := hchild x w ys hw hfit hs
      omega
  | succ t ih =>
    intro x w hw hfit hr
    cases hs : step x with
    | none => simp [run, hs]
    | some ys =>
      obtain ⟨y, hy, hfy, hlt⟩ := hchild x w ys hw hfit hs
      have hrt : r y ≤ t := by omega
      have hany : ys.any (run step t) = true :=
        List.any_eq_true.mpr ⟨y, hy, ih y w hw hfy hrt⟩
      simpa [run, hs] using hany

end BreakpointCenterChallenge
