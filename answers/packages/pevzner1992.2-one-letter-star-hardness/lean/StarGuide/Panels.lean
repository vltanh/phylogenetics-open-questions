module

public import StarGuide.Structures

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X J σ : Type} {δ : Option σ → Option σ → ℤ}
    {A B : Panel X σ} {c : X} {S : X → Prop}

theorem raw_cons (a : X → Option σ) (A : Panel X σ) (x : X) :
    raw (a :: A) x = (a x).toList ++ raw A x := by
  cases h : a x <;> simp [raw,h]

theorem cost_cons (δ : Option σ → Option σ → ℤ) (a : X → Option σ)
    (A : Panel X σ) (u v : X) :
    panelCost δ (a :: A) u v = δ (a u) (a v) + panelCost δ A u v := by
  simp [panelCost]

theorem agrees_cons (h : agrees δ S A B) {a b : X → Option σ}
    (he : ∀ x, S x → a x = b x) : agrees δ S (a :: A) (b :: B) := by
  constructor
  · intro x hx
    rw [raw_cons,raw_cons,he x hx,h.1 x hx]
  · intro x y hx hy
    rw [cost_cons,cost_cons,he x hx,he y hy,h.2 x y hx hy]

theorem agrees_gap (hδ : δ none none = 0) (h : agrees δ S A B)
    {a : X → Option σ} (he : ∀ x, S x → a x = none) : agrees δ S (a :: A) B := by
  constructor
  · intro x hx
    simp [raw_cons,he x hx,h.1 x hx]
  · intro x y hx hy
    rw [cost_cons,he x hx,he y hy,hδ,zero_add,h.2 x y hx hy]

theorem piece_left (S : X → Prop) (a b : X → Option σ) :
    ∀ x, S x → piece S a b x = a x := by
  intro x hx
  simp [piece,hx]

theorem piece_right (S : X → Prop) {a b : X → Option σ} (h : a c = b c) :
    ∀ x, side c S x → piece S a b x = b x := by
  rintro x (rfl|hx)
  · simp [piece,h]
  · simp [piece,hx]

theorem glue_pair (hδ : δ none none = 0) (he : raw A c = raw B c) (S : X → Prop) :
    ∃ C, agrees δ S C A ∧ agrees δ (side c S) C B := by
  induction A generalizing B with
  | nil =>
    induction B with
    | nil => exact ⟨[],⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩,⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩⟩
    | cons b B ih =>
      cases hb : b c with
      | some t => simp [hb,raw] at he
      | none =>
        rw [raw_cons,hb] at he
        obtain ⟨C,h₁,h₂⟩ := ih he
        exact ⟨piece S (fun _ => none) b :: C,
          agrees_gap hδ h₁ (piece_left _ _ _),agrees_cons h₂ (piece_right _ hb.symm)⟩
  | cons a A ih =>
    cases ha : a c with
    | none =>
      rw [raw_cons,ha] at he
      obtain ⟨C,h₁,h₂⟩ := ih he
      exact ⟨piece S a (fun _ => none) :: C,
        agrees_cons h₁ (piece_left _ _ _),agrees_gap hδ h₂ (piece_right _ ha)⟩
    | some t =>
      induction B with
      | nil => simp [ha,raw] at he
      | cons b B ih' =>
        cases hb : b c with
        | none =>
          rw [raw_cons b,hb] at he
          obtain ⟨C,h₁,h₂⟩ := ih' he
          exact ⟨piece S (fun _ => none) b :: C,
            agrees_gap hδ h₁ (piece_left _ _ _),agrees_cons h₂ (piece_right _ hb.symm)⟩
        | some u =>
          simp only [raw_cons,ha,hb,Option.toList_some,List.cons_append,List.nil_append,
            List.cons.injEq] at he
          obtain ⟨C,h₁,h₂⟩ := ih he.2
          have h : a c = b c := by rw [ha,hb,he.1]
          exact ⟨piece S a b :: C,agrees_cons h₁ (piece_left _ _ _),
            agrees_cons h₂ (piece_right _ h)⟩

theorem agrees_trans {C : Panel X σ} {T : X → Prop} (h₁ : agrees δ S A B)
    (h₂ : agrees δ T B C) (h : ∀ x, T x → S x) : agrees δ T A C := by
  refine ⟨fun x hx => (h₁.1 x (h x hx)).trans (h₂.1 x hx), ?_⟩
  intro x y hx hy
  exact (h₁.2 x y (h x hx) (h y hy)).trans (h₂.2 x y hx hy)

theorem glue_family [Fintype J] (hδ : δ none none = 0)
    (c : X) (key : X → J) (F : J → Panel X σ)
    (hc : ∀ i, raw (F i) c = raw (F (key c)) c) :
    ∃ C, ∀ i, agrees δ (fun x => x = c ∨ key x = i) C (F i) := by
  suffices h : ∀ U : Finset J, ∃ C, raw C c = raw (F (key c)) c ∧
      ∀ i ∈ U, agrees δ (fun x => x = c ∨ key x = i) C (F i) by
    obtain ⟨C,_,hC⟩ := h univ
    exact ⟨C,fun i => hC i (mem_univ _)⟩
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨F (key c),rfl,by simp⟩
  | @insert i U hi ih =>
    obtain ⟨B,hb,hB⟩ := ih
    obtain ⟨C,h₁,h₂⟩ := glue_pair hδ ((hc i).trans hb.symm) (fun x => x = c ∨ key x = i)
    refine ⟨C,(h₁.1 c (Or.inl rfl)).trans (hc i),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact h₁
    · refine agrees_trans h₂ (hB j hj) ?_
      rintro x (h|h)
      · exact Or.inl h
      · by_cases hx : x = c
        · exact Or.inl hx
        · refine Or.inr (fun hh => ?_)
          have he : j = i := h.symm.trans (hh.resolve_left hx)
          exact hi (he ▸ hj)

theorem panel_properties (hδ : metricCost δ) (A : Panel X σ) (x y c : X) :
    0 ≤ panelCost δ A x y ∧
    panelCost δ A x y ≤ panelCost δ A c x + panelCost δ A c y := by
  induction A with
  | nil => simp [panelCost]
  | cons a A ih =>
    have hn := hδ.2.1 (a x) (a y)
    have ht := hδ.2.2.2 (a x) (a c) (a y)
    rw [hδ.2.2.1 (a x) (a c)] at ht
    simp only [cost_cons]
    constructor <;> omega

end

end StarGuide
