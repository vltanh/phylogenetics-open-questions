import StochasticConsensus.Defs

namespace StochasticConsensus
open scoped BigOperators
noncomputable section

variable {S T V : Type*} [Fintype S] [Fintype T] [Fintype V]
  [DecidableEq S] [DecidableEq T] [DecidableEq V]

/-- A literal finite probability law. -/
structure Law (S : Type*) [Fintype S] where
  mass : S → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

@[ext] theorem Law.ext_mass {p q : Law S} (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p with
  | mk pm pn pt =>
    cases q with
    | mk qm qn qt =>
      have he : pm = qm := funext h
      cases he
      rfl

def Law.map (p : Law S) (f : S → T) : Law T where
  mass := push f p.mass
  nonneg := by
    intro t
    unfold push
    apply Finset.sum_nonneg
    intro s hs
    split_ifs
    · exact p.nonneg s
    · exact le_rfl
  total := by
    unfold push
    rw [Finset.sum_comm]
    simpa [eq_comm] using p.total

def Law.event (p : Law S) (A : S → Prop) : ℝ := by
  classical
  exact ∑ x, if A x then p.mass x else 0

theorem Law.event_congr (p : Law S) {A B : S → Prop}
    (h : ∀ x, A x ↔ B x) : p.event A = p.event B := by
  classical
  unfold Law.event
  apply Finset.sum_congr rfl
  intro x hx
  simp only [h x]

theorem Law.event_nonneg (p : Law S) (A : S → Prop) : 0 ≤ p.event A := by
  classical
  unfold Law.event
  apply Finset.sum_nonneg
  intro x hx
  split_ifs
  · exact p.nonneg x
  · exact le_rfl

theorem Law.event_le_one (p : Law S) (A : S → Prop) : p.event A ≤ 1 := by
  classical
  rw [← p.total]
  unfold Law.event
  apply Finset.sum_le_sum
  intro x hx
  split_ifs
  · exact le_rfl
  · exact p.nonneg x

theorem Law.event_eq_one_of_forall (p : Law S) {A : S → Prop} (h : ∀ x, A x) :
    p.event A = 1 := by
  classical
  simpa [Law.event, h] using p.total

theorem Law.event_mono (p : Law S) {A B : S → Prop} (h : ∀ x, A x → B x) :
    p.event A ≤ p.event B := by
  classical
  unfold Law.event
  apply Finset.sum_le_sum
  intro x hx
  by_cases ha : A x
  · simp [ha, h x ha]
  · by_cases hb : B x
    · simpa [ha, hb] using p.nonneg x
    · simp [ha, hb]

theorem Law.event_union_le (p : Law S) (A B : S → Prop) :
    p.event (fun x => A x ∨ B x) ≤ p.event A + p.event B := by
  classical
  unfold Law.event
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases ha : A x <;> by_cases hb : B x <;>
    simp [ha, hb] <;> linarith [p.nonneg x]

theorem Law.event_union_eq_add (p : Law S) (A B : S → Prop)
    (hd : ∀ x, 0 < p.mass x → ¬ (A x ∧ B x)) :
    p.event (fun x => A x ∨ B x) = p.event A + p.event B := by
  classical
  unfold Law.event
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases ha : A x
  · by_cases hb : B x
    · have hz : p.mass x = 0 := le_antisymm
        (le_of_not_gt (fun hp => hd x hp ⟨ha, hb⟩)) (p.nonneg x)
      simp [ha, hb, hz]
    · simp [ha, hb]
  · simp [ha]

theorem Law.event_two_le_one (p : Law S) (A B : S → Prop)
    (hd : ∀ x, 0 < p.mass x → ¬ (A x ∧ B x)) :
    p.event A + p.event B ≤ 1 := by
  rw [← p.event_union_eq_add A B hd]
  exact p.event_le_one _

theorem Law.event_three_le_one (p : Law S) (A B C : S → Prop)
    (hab : ∀ x, 0 < p.mass x → ¬ (A x ∧ B x))
    (hac : ∀ x, 0 < p.mass x → ¬ (A x ∧ C x))
    (hbc : ∀ x, 0 < p.mass x → ¬ (B x ∧ C x)) :
    p.event A + p.event B + p.event C ≤ 1 := by
  rw [← p.event_union_eq_add A B hab]
  apply p.event_two_le_one
  intro x hp h
  rcases h.1 with ha | hb
  · exact hac x hp ⟨ha, h.2⟩
  · exact hbc x hp ⟨hb, h.2⟩

theorem Law.event_map (p : Law S) (f : S → T) (A : T → Prop) :
    (p.map f).event A = p.event (fun x => A (f x)) := by
  classical
  change (∑ t, if A t then (∑ s, if f s = t then p.mass s else 0) else 0) =
    ∑ s, if A (f s) then p.mass s else 0
  calc
    (∑ t, if A t then (∑ s, if f s = t then p.mass s else 0) else 0) =
        ∑ t, ∑ s, if A t then (if f s = t then p.mass s else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases h : A t <;> simp [h]
    _ = ∑ s, ∑ t, if A t then (if f s = t then p.mass s else 0) else 0 :=
      Finset.sum_comm
    _ = ∑ s, if A (f s) then p.mass s else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_eq_single (f s)]
      · simp
      · intro t ht hne
        simp [Ne.symm hne]
      · simp

theorem Law.mass_eq_event (p : Law S) (s : S) :
    p.mass s = p.event (fun x => x = s) := by
  classical
  unfold Law.event
  rw [Finset.sum_eq_single s]
  · simp
  · intro u _ hu; simp [hu]
  · simp

theorem Law.map_map (p : Law S) (f : S → T) (g : T → V) :
    (p.map f).map g = p.map (g ∘ f) := by
  apply Law.ext_mass
  intro v
  rw [((p.map f).map g).mass_eq_event v, (p.map (g ∘ f)).mass_eq_event v]
  rw [Law.event_map, Law.event_map, Law.event_map]
  rfl

def Law.uniform (S : Type*) [Fintype S] [Nonempty S] : Law S where
  mass _ := (Fintype.card S : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card S : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card S ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul, hn]

theorem Law.uniform_reindex [Nonempty S] (f : S → T) (e : Equiv.Perm S) :
    (Law.uniform S).map (f ∘ e) = (Law.uniform S).map f := by
  apply Law.ext_mass
  intro t
  exact Equiv.sum_comp e (fun s => if f s = t then (Fintype.card S : ℝ)⁻¹ else 0)

theorem Law.map_const_mass (p : Law S) (t : T) :
    (p.map (fun _ => t)).mass = point t := by
  classical
  ext z
  by_cases h : t = z
  · subst z
    simpa [Law.map, push, point] using p.total
  · simp [Law.map, push, point, h, Ne.symm h]

/-- The four-taxon argument only needs these three event inequalities. -/
theorem event_five_sixths (p : Law S) (A B C : S → Prop)
    (hcover : ∀ x, C x → A x ∨ B x)
    (hA : p.event A ≤ (1 : ℝ) / 3) (hB : p.event B ≤ (1 : ℝ) / 2) :
    p.event C ≤ (5 : ℝ) / 6 := by
  have hm := p.event_mono hcover
  have hu := p.event_union_le A B
  linarith

theorem event_five_sixths_robust (p : Law S) (A B C : S → Prop)
    (hcover : ∀ x, C x → A x ∨ B x) (ε₁ ε₂ : ℝ)
    (hA : p.event A ≤ (1 : ℝ) / 3 + ε₁)
    (hB : p.event B ≤ (1 : ℝ) / 2 + ε₂) :
    p.event C ≤ (5 : ℝ) / 6 + ε₁ + ε₂ := by
  have hm := p.event_mono hcover
  have hu := p.event_union_le A B
  linarith

theorem one_twelfth_error (ε₁ ε₂ : ℝ) (h : 1 ≤ (5 : ℝ) / 6 + ε₁ + ε₂) :
    (1 : ℝ) / 12 ≤ max ε₁ ε₂ := by
  have h₁ := le_max_left ε₁ ε₂
  have h₂ := le_max_right ε₁ ε₂
  linarith

end
end StochasticConsensus
