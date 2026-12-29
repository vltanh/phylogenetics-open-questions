module

public import QuartetOracle.Reach
public import QuartetOracle.SeamDefs

@[expose] public section

namespace QuartetOracle

variable {I V W : Type} {E : Graph V} {F : Graph W} {p : I → V} {q : I → W}
  {P : Sum V W → Prop} {R : V → Prop} {a b : V}

theorem project_walk (h : Reach (seam E F p q) P (.inl a) (.inl b)) :
    Reach (shortcuts E p) (fun x => P (.inl x)) a b := by
  let T := Reach (shortcuts E p) (fun x => P (.inl x)) a
  let S : Sum V W → Prop := Sum.elim T (fun _ => ∃ i, T (p i))
  suffices ∀ x, Reach (seam E F p q) P (.inl a) x → S x from this _ h
  intro x hx
  induction hx with
  | refl ha => exact Reach.refl ha
  | @tail y z _ e hz ih =>
    cases y <;> cases z
    · exact Reach.tail ih (.inl e) hz
    · obtain ⟨i, rfl, _⟩ := e
      exact ⟨i, ih⟩
    · obtain ⟨i, _, rfl⟩ := e
      obtain ⟨j, hj⟩ := ih
      exact Reach.tail hj (.inr ⟨j, i, rfl, rfl⟩) hz
    · exact ih

theorem erase_shortcuts (h : Reach (shortcuts E p) R a b)
    (hu : ∀ i j, R (p i) → R (p j) → i = j) :
    Reach E R a b := by
  induction h with
  | refl h => exact .refl h
  | @tail _ _ h e hz ih =>
    rcases e with he | ⟨i, j, rfl, rfl⟩
    · exact .tail ih he hz
    · rw [← hu i j h.finish hz]
      exact ih

private theorem lift_walk (h : Reach (shortcuts E p) R a b)
    (rc : ∀ x, R x → P (.inl x))
    (rout : (∃ i j, i ≠ j ∧ R (p i) ∧ R (p j)) → ∀ x, P (.inr x))
    (hF : Connected F) :
    Reach (seam E F p q) P (.inl a) (.inl b) := by
  induction h with
  | refl h => exact .refl (rc _ h)
  | @tail _ _ h e hz ih =>
    rcases e with he | ⟨i, j, rfl, rfl⟩
    · exact .tail ih he (rc _ hz)
    · by_cases ij : i = j
      · subst j
        exact ih
      have hr := rout ⟨i, j, ij, h.finish, hz⟩
      have via : Reach (seam E F p q) P (.inr (q i)) (.inr (q j)) :=
        (hF (q i) (q j)).map Sum.inr P (fun x _ => hr x) (fun _ _ e => e)
      have e₁ : seam E F p q (.inl (p i)) (.inr (q i)) := ⟨i, rfl, rfl⟩
      have e₂ : seam E F p q (.inr (q j)) (.inl (p j)) := ⟨j, rfl, rfl⟩
      exact .tail ((ih.tail e₁ (hr _)).trans via) e₂ (rc _ hz)

private theorem collide [Fintype I] (size : Fintype.card I ≤ 3)
    {i j k l : I} (ij : i ≠ j) (kl : k ≠ l) (hi : R (p i)) (hj : R (p j))
    (hk : ¬R (p k)) (hl : ¬R (p l)) : False := by
  classical
  let f : Fin 4 → I := ![i,j,k,l]
  have ik : i ≠ k := fun h => hk (h ▸ hi)
  have jk : j ≠ k := fun h => hk (h ▸ hj)
  have il : i ≠ l := fun h => hl (h ▸ hi)
  have jl : j ≠ l := fun h => hl (h ▸ hj)
  have hinj : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [f, ij, kl, ik, jk, il, jl, Ne.symm ij, Ne.symm kl, Ne.symm ik,
        Ne.symm jk, Ne.symm il, Ne.symm jl]
  have t := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at t
  omega

theorem empty_side [Fintype I] (E : Graph V) (F : Graph W) (p : I → V) (q : I → W)
    (size : Fintype.card I ≤ 3) (hF : Connected F) (a b c d : V) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (shortcuts E p) a b c d := by
  classical
  constructor
  · rintro ⟨P, h, k⟩
    exact ⟨fun x => P (.inl x), project_walk h, project_walk k⟩
  · rintro ⟨R, h, k⟩
    let P : Sum V W → Prop :=
      Sum.elim R (fun _ => ∃ i j, i ≠ j ∧ R (p i) ∧ R (p j))
    refine ⟨P, lift_walk h (fun _ r => r) (fun u _ => u) hF,
      lift_walk k (fun _ r => r) ?_ hF⟩
    rintro ⟨i,j,hij,hi,hj⟩ _ ⟨u,v,huv,hu,hv⟩
    exact collide size huv hij hu hv hi hj

theorem hub_replace [Fintype I] (E : Graph V) (F : Graph W) (p : I → V) (q : I → W)
    (size : Fintype.card I ≤ 3) (hF : Connected F) (a b c d : V) :
    Quartet (seam E F p q) (.inl a) (.inl b) (.inl c) (.inl d) ↔
      Quartet (hub E p) (.inl a) (.inl b) (.inl c) (.inl d) := by
  have hc : Connected (fun _ _ : Unit => False) := by
    intro x y
    cases x
    cases y
    exact .refl trivial
  exact (empty_side E F p q size hF a b c d).trans
    (empty_side E _ p (fun _ => ()) size hc a b c d).symm

end QuartetOracle
