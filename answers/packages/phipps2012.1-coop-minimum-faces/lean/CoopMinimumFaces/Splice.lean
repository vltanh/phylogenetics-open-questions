module

public import CoopMinimumFaces.Encode

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable {f g σ : Perm D} {s A : Set D}

theorem keep_set (h : ∀ y, y ∉ s → σ y = y) (hx : x ∈ s) : σ x ∈ s := by
  by_contra hn
  apply hn
  rw [σ.injective (h _ hn)]
  exact hx

variable [Finite D]

theorem firstReturn_left (f σ : Perm D) (h : ∀ y, y ∉ s → σ y = y) :
    (σ * f).firstReturn s = σ * f.firstReturn s := by
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨h0, hs, hm⟩ := f.returnTime_spec hx
    have step : ∀ i, 0 < i → i ≤ f.returnTime s x → ((σ * f) ^ i) x = σ ((f ^ i) x) := by
      intro i hp hi
      induction i with
      | zero => omega
      | succ i ih =>
        rcases Nat.eq_zero_or_pos i with rfl | h'
        · simp
        · rw [pow_succ', Perm.mul_apply, ih h' (by omega), h _ (hm _ h' hi), pow_succ' f, Perm.mul_apply, Perm.mul_apply]
    have live : ((σ*f) ^ f.returnTime s x) x ∈ s := by
      rw [step _ h0 le_rfl]
      exact keep_set h hs
    have wait : ∀ i, 0 < i → i < f.returnTime s x → ((σ*f)^i) x ∉ s := by
      intro i h1 h2
      rw [step i h1 h2.le, h _ (hm i h1 h2)]
      exact hm _ h1 h2
    rw [firstReturn_eq_pow _ hx h0 live wait, Perm.mul_apply, firstReturn_apply _ hx, step _ h0 le_rfl]
  · rw [firstReturn_apply_of_notMem _ hx, Perm.mul_apply, firstReturn_apply_of_notMem _ hx, h _ hx]

theorem fixed_return (L : Layout M w t) : M.rot.firstReturn (Set.range t) = 1 := by
  ext x
  by_cases hx : x ∈ Set.range t
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, e⟩ := M.rot.firstReturn_mem (s := Set.range t) (Set.mem_range_self i)
    have h : M.SameVertex (t i) (t j) := by
      rw [e, firstReturn_apply _ (Set.mem_range_self i)]
      exact sameCycle_pow_right.mpr (SameCycle.refl _ _)
    rw [← e, ← L.sep h]
    rfl
  · exact M.rot.firstReturn_apply_of_notMem hx

def hits (f : Perm D) (s : Set D) : Set D := {x | ∃ y ∈ s, f.SameCycle x y}
def cycleClass (f : Perm D) (x : D) : Set D := {y | f.SameCycle x y}

omit [Finite D] in
theorem class_eq : cycleClass f x = cycleClass f y ↔ f.SameCycle x y :=
  Set.setOf_eq_setOf_iff (SameCycle.equivalence _)

omit [Finite D] in
theorem hit_equiv (h : f.SameCycle x y) : x ∈ hits f s ↔ y ∈ hits f s := by
  exact ⟨fun ⟨z,hz,e⟩ => ⟨z,hz,h.symm.trans e⟩, fun ⟨z,hz,e⟩ => ⟨z,hz,h.trans e⟩⟩

omit [Finite D] in
theorem class_inside (h : s ⊆ A) :
    cycleClass f '' (A ∩ hits f s) = cycleClass f '' s := by
  ext C
  constructor
  · rintro ⟨x, ⟨_, y, hy, e⟩, rfl⟩
    exact ⟨y, hy, class_eq.mpr e.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨h hx, x, hx, SameCycle.refl _ _⟩, rfl⟩

theorem class_outside (eq : ∀ y, f y ∉ s → g y = f y) (h : x ∉ hits f s) :
    cycleClass g x = cycleClass f x := by
  ext y
  exact sameCycle_iff_of_eqOn (u := x) (σ := f) (τ := g)
    (fun z hz => eq z fun h' => h ⟨_, h', sameCycle_apply_right.mpr hz⟩) y

theorem splice_count (f σ : Perm D) (h : ∀ y, y ∉ s → σ y = y) (hs : s ⊆ A) :
    (cycleClass (σ*f) '' A).ncard + (cycleClass f '' s).ncard =
      (cycleClass f '' A).ncard + (cycleClass (σ*f) '' s).ncard := by
  let g := σ * f
  have out : ∀ x, x ∉ hits f s → cycleClass g x = cycleClass f x :=
    fun _ hx => class_outside (fun y hy => h (f y) hy) hx
  have out' : ∀ x, x ∉ hits g s → cycleClass f x = cycleClass g x := by
    refine fun _ hx => class_outside (fun y hy => ?_) hx
    have hy' : f y ∉ s := fun e => hy (keep_set (σ := σ) (x := f y) h e)
    exact (h (f y) hy').symm
  have eq : hits g s = hits f s := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      by_contra he
      exact he ⟨y, hy, show y ∈ cycleClass f x by rw [← out x he]; exact e⟩
    · rintro ⟨y, hy, e⟩
      by_contra he
      exact he ⟨y, hy, show y ∈ cycleClass g x by rw [← out' x he]; exact e⟩
  have card : (cycleClass g '' A).ncard + (cycleClass f '' (A ∩ hits f s)).ncard =
      (cycleClass f '' A).ncard + (cycleClass g '' (A ∩ hits f s)).ncard :=
    Set.ncard_image_setOf_add_eq (r := f.SameCycle) (r' := g.SameCycle)
      (E := hits f s) (S := A) (fun _ _ => SameCycle.refl _ _)
      (fun _ _ => SameCycle.refl _ _) (Set.Subset.refl _)
      (fun _ _ _ he => hit_equiv he) (fun x hx hn => ⟨hx, out x hn⟩)
  rw [class_inside hs, ← eq, class_inside hs] at card
  exact card

omit [Finite D] in
theorem split_size (h : ∀ ⦃i j⦄, f.SameCycle (t i) (t j) → i = j) :
    (cycleClass f '' Set.range t).ncard = n := by
  rw [← Set.range_comp]
  have hi : Function.Injective (cycleClass f ∘ t) := fun _ _ e => h (class_eq.mp e)
  rw [Set.ncard_range_of_injective hi, Nat.card_fin]

omit [Finite D] in
theorem joined_size (hn : 0 < n) (h : ∀ i j, f.SameCycle (t i) (t j)) :
    (cycleClass f '' Set.range t).ncard = 1 := by
  apply Set.ncard_eq_one.mpr
  let a : Fin n := ⟨0, hn⟩
  refine ⟨cycleClass f (t a), ?_⟩
  ext C
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact class_eq.mpr (h i a)
  · intro e
    exact ⟨_, Set.mem_range_self a, (show C = _ from e).symm⟩

end
end CoopMinimumFaces
