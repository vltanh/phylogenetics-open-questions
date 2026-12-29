module

public import FitchCompletion.Ranking
public import FitchCompletion.Construction

@[expose] public section

namespace FitchCompletion

open Finset
variable {n : ℕ} {G : Matrix n} {x y : Vertex n}

variable {V : Type} [Fintype V]

noncomputable def number (x : V) := (Fintype.equivFin V x).val + 1

noncomputable def address (r : V → ℕ) (x : V) := tip (r x) (number x)

theorem unique_address (r : V → ℕ) (x y : V) (h : address r x <+: address r y) :
    x = y := by
  have k := ((tip_prefix_tip (r x) (r y) (number x) (number y)
    (Nat.succ_pos _) (Nat.succ_pos _)).mp h).2
  exact (Fintype.equivFin V).injective (Fin.ext (Nat.add_right_cancel k))

noncomputable def marked (r : V → ℕ) (s : V → Bool) (x : V) :=
  if s x then zeros (r x) else address r x

noncomputable def spineModel (r : V → ℕ) (s : V → Bool) : MarkedTree V where
  path := address r
  prefix_free := unique_address r
  marks := univ.toList.map (marked r s)

theorem spine_incoming (r : V → ℕ) (s : V → Bool) (x y : V) :
    (spineModel r s).arc x y ↔ x ≠ y ∧ (s y = true → r x < r y) := by
  have pre (d : ℕ) (u : V) : zeros d <+: address r u ↔ d ≤ r u :=
    zeros_prefix_tip _ _ _ (Nat.succ_pos _)
  have member : marked r s y ∈ (spineModel r s).marks :=
    List.mem_map.mpr ⟨y,by simp,rfl⟩
  constructor
  · rintro ⟨ne,p,h,py,px⟩
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    change marked r s z <+: address r y at py
    change ¬ marked r s z <+: address r x at px
    refine ⟨ne,fun a => ?_⟩
    by_cases b : s z = true
    · rw [marked,ite_eq_left b,pre] at py px
      omega
    · rw [marked,ite_eq_right b] at py
      exact False.elim (b ((unique_address r z y py) ▸ a))
  · rintro ⟨ne,h⟩
    refine ⟨ne,marked r s y,member,?_,?_⟩
    · change marked r s y <+: address r y
      rw [marked]
      split
      · exact (pre _ _).mpr le_rfl
      · exact List.prefix_rfl
    · change ¬ marked r s y <+: address r x
      rw [marked]
      split
      · next a => exact fun d => (not_lt_of_ge ((pre _ _).mp d)) (h a)
      · exact fun d => ne (unique_address r _ _ d).symm

/-- `lem:spine` Prefix-free addresses realize a ranked spine with marked private tips. -/
theorem spine_prescribed (r : V → ℕ) (s : V → Bool) :
    ∃ T : MarkedTree V, ∀ x y, T.arc x y ↔ x ≠ y ∧ (s y = true → r x < r y) := by
  exact ⟨spineModel r s,spine_incoming r s⟩

def original : Vertex n → Bool
  | .inl _ => true
  | .inr _ => false

/-- `lem:input` The graph of each layout has a marked-tree witness. -/
theorem fit_fitch (G : Matrix n) (p : Layout n) : Fitch (fit G p) := by
  obtain ⟨T,a⟩ := spine_prescribed (level G p) original
  refine ⟨T,fun x y => ?_⟩
  rw [a]
  cases y with
  | inr a => simp [fit,original]
  | inl i =>
    change level G p x < (p i).val ↔ x ≠ .inl i ∧ (true = true → level G p x < (p i).val)
    exact ⟨fun h => ⟨fun e => by subst x;exact (lt_irrefl _) h,fun _ => h⟩,fun h => h.2 rfl⟩

end FitchCompletion
