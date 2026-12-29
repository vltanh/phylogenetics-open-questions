module

public import TriangleCoordinates.PlanDefs
public import TriangleCoordinates.Network

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem message_exact {X : Type} (ok : X → Prop) (score : X → ℝ)
    (h : ∀ x, ok x → score x ≤ 5/4) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b < a * message ok score ↔ ∃ x, ok x ∧ b < a * score x := by
  let S := {z : ℝ | z = 0 ∨ ∃ x, ok x ∧ score x = z}
  have h0 : 0 ∈ S := Or.inl rfl
  have hS : BddAbove S := by
    refine ⟨5/4,?_⟩
    rintro z (rfl|⟨x,hx,rfl⟩)
    · norm_num
    · exact h x hx
  constructor
  · intro hm
    by_contra hno
    have hle : sSup S ≤ b/a := by
      refine csSup_le ⟨0,h0⟩ ?_
      rintro z (rfl|⟨x,hx,rfl⟩)
      · exact (div_pos hb ha).le
      · apply (le_div_iff₀' ha).2
        exact le_of_not_gt (fun hgt => hno ⟨x,hx,hgt⟩)
    exact not_lt_of_ge ((le_div_iff₀' ha).mp hle) hm
  · rintro ⟨x,hx,hgt⟩
    have hxS : score x ∈ S := Or.inr ⟨x,hx,rfl⟩
    exact lt_of_lt_of_le hgt (mul_le_mul_of_nonneg_left (le_csSup hS hxS) ha.le)

theorem passes_local {I E : Type} (w : Wiring I E) (s : Search I E)
    (p : Plan I E) (r : ℝ) (h : passes w s p r) : localTest w s (root p) r := by
  induction p with
  | tip i => exact h
  | link p q e t ih _ => exact ih h.1
  | join p q ih _ => exact ih h.1

theorem passes_link {I E : Type} (w : Wiring I E) (s : Search I E)
    (p q : Plan I E) (e : E) (t : Port) (r : ℝ) :
    passes w s (.link p q e t) r ↔ passes w s p r ∧ 0 < s.weight e ∧
      ∃ z, passes w s q z ∧ s.weight e <
        signal s (root p) (w.first e).2 r * signal s (root q) t z := by
  rw [passes]
  by_cases hp : passes w s p r
  · by_cases he : 0 < s.weight e
    · have h₁ : 0 < signal s (root p) (w.first e).2 r := (gain_bounds _ (lift_admissible _ _ (passes_local w s p r hp).1).1
          (w.first e).2).1
      have h₂ : ∀ z, passes w s q z → signal s (root q) t z ≤ 5/4 := by
        intro z hz
        exact (gain_bounds _ (lift_admissible _ _ (passes_local w s q z hz).1).1 t).2
      rw [message_exact _ _ h₂ _ _ h₁ he]
    · simp [he]
  · simp [hp]

theorem root_inside {I E : Type} (p : Plan I E) : inside p (root p) := by
  induction p with
  | tip i => exact rfl
  | link p q e t ih _ => exact Or.inl ih
  | join p q ih _ => exact Or.inl ih

theorem endpoint_inside {I E : Type} (w : Wiring I E) (p : Plan I E)
    (h : treePlan w p) (f : E) (hf : used p f) :
    inside p (w.first f).1 ∧ ∀ z, w.second f = some z → inside p z.1 := by
  induction p with
  | tip i => exact False.elim hf
  | join p q ih ih' =>
    rcases hf with hp|hq
    · obtain ⟨a,b⟩ := ih h.1 hp
      exact ⟨Or.inl a,fun z hz => Or.inl (b z hz)⟩
    · obtain ⟨a,b⟩ := ih' h.2.1 hq
      exact ⟨Or.inr a,fun z hz => Or.inr (b z hz)⟩
  | link p q e t ih ih' =>
    rcases hf with hp|hq|rfl
    · obtain ⟨a,b⟩ := ih h.1 hp
      exact ⟨Or.inl a,fun z hz => Or.inl (b z hz)⟩
    · obtain ⟨a,b⟩ := ih' h.2.1 hq
      exact ⟨Or.inr a,fun z hz => Or.inr (b z hz)⟩
    · obtain ⟨_,_,_,ha,hb⟩ := h
      rw [ha,hb]
      refine ⟨Or.inl (root_inside _),?_⟩
      rintro z hz
      cases Option.some.inj hz
      exact Or.inr (root_inside _)

theorem fits_congr {I E : Type} (w : Wiring I E) (s : Search I E) (p : Plan I E)
    (h : treePlan w p) (x y : I → ℝ) (hx : fits w s p x)
    (he : ∀ i, inside p i → y i = x i) : fits w s p y := by
  refine ⟨fun i hi => by rw [he i hi]; exact hx.1 _ hi,?_⟩
  intro e hpe
  obtain ⟨h₁,h₂⟩ := endpoint_inside w p h e hpe
  have hv := hx.2 e hpe
  simp only [capacity,join,candidate] at hv ⊢
  rw [he _ h₁]
  cases h' : w.second e with
  | none => simpa only [h'] using hv
  | some z => simpa only [h',he _ (h₂ z h')] using hv

theorem combine {I E : Type} (w : Wiring I E) (s : Search I E) (p q : Plan I E)
    (hp : treePlan w p) (hq : treePlan w q) (h : ∀ i, inside p i → ¬inside q i)
    (x y : I → ℝ) (hx : fits w s p x) (hy : fits w s q y) :
    ∃ z, fits w s p z ∧ fits w s q z ∧ z (root p) = x (root p) ∧ z (root q) = y (root q) := by
  classical
  let z (i : I) := if inside p i then x i else y i
  have he (i : I) (hi : inside p i) : z i = x i := by simp [z,hi]
  have hf (i : I) (hi : inside q i) : z i = y i := by
    have hn : ¬ inside p i := fun hu => h i hu hi
    simp [z,hn]
  exact ⟨z,fits_congr w s p hp x z hx he,fits_congr w s q hq y z hy hf,
    he _ (root_inside _),hf _ (root_inside _)⟩

end

end TriangleCoordinates
