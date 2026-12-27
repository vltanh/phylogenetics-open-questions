module

public import CoopMinimumFaces.Journey

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {g : PlaneMap} {n : ℕ}

theorem any_source (h : diskEmbedded g) (hn : 2 ≤ g.terminals.length)
    (v : ℕ) (hv : v ∈ g.vertices) : ∃ a ∈ dartSet g, source g a = v := by
  have ht : ∃ u ∈ g.vertices, u ≠ v := by
    by_contra! all
    have hs : g.vertices ⊆ {v} := fun x hx => mem_singleton.mpr (all _ hx)
    have hc := card_le_card hs
    rw [card_singleton] at hc
    have := terminals_le h
    omega
  obtain ⟨u, hu, ne⟩ := ht
  obtain ⟨p, hp⟩ := h.2.1 v hv u hu
  cases p with
  | nil => exact (ne (show v = u from hp).symm).elim
  | cons a p => exact ⟨a, hp.1, hp.2.1⟩

theorem lift_perm (n : ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f ↑(dartSet g))
    (hc : ∀ a ∈ dartSet g, f a ∈ dartSet g) :
    ∃ p : Perm (Fin (2*g.edges.length + n)),
      (∀ x, x.val ∈ dartSet g → (p x).val = f x.val) ∧
      ∀ x, x.val ∉ dartSet g → p x = x := by
  let D := Fin (2*g.edges.length + n)
  let F := fun x : D => if h : x.val ∈ dartSet g then
      (⟨f x.val, (in_dartSet.mp (hc _ h)).trans_le (Nat.le_add_right _ n)⟩ : D) else x
  have fi : Function.Injective F := by
    intro x y e
    have r := congrArg Fin.val e
    by_cases hx : x.val ∈ dartSet g <;> by_cases hy : y.val ∈ dartSet g <;>
      simp only [F, hx, hy, ↓reduceDIte] at r
    · exact Fin.ext (hf hx hy r)
    · exact (hy (r ▸ hc _ hx)).elim
    · exact (hx (r.symm ▸ hc _ hy)).elim
    · exact Fin.ext r
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp fi), ?_, ?_⟩
  · intro x hx
    change (F x).val = _
    simp only [F, hx, ↓reduceDIte]
  · intro x hx
    change F x = _
    simp only [F, hx, ↓reduceDIte]

def room (M : CombinatorialMap (Fin n)) (k : ℕ) : Prop :=
  ∃ a b : Fin k → Fin n, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ (∀ i, a i ∉ M.darts) ∧ ∀ i, b i ∉ M.darts

theorem decode (h : diskEmbedded g) (hn : 2 ≤ g.terminals.length) (n : ℕ) :
    ∃ M : CombinatorialMap (Fin (2*g.edges.length + 2*n)), room M n ∧ Nonempty (Coding M g) := by
  let F := fun a => (g.rotation (source g a)).formPerm a
  have hf : ∀ a ∈ dartSet g, F a ∈ dartSet g ∧ source g (F a) = source g a := by
    intro a ha
    have h' := (h.1.2 _ (source_mem h.1 ha)).2
    exact (h' _).mp (List.formPerm_apply_mem_of_mem ((h' a).mpr ⟨ha, rfl⟩))
  have hi : Set.InjOn F ↑(dartSet g) := by
    intro a ha b hb he
    have e := (hf _ ha).2.symm.trans ((congrArg (source g) he).trans (hf _ hb).2)
    unfold F at he
    rw [e] at he
    exact (g.rotation _).formPerm.injective he
  obtain ⟨rot, hrot, fixed⟩ := lift_perm (2*n) F hi (fun _ hx => (hf _ hx).1)
  obtain ⟨rev, hrev, rest⟩ := lift_perm (g := g) (2*n) twin
    (fun x _ y _ he => by simpa using congrArg twin he) (fun _ => twin_dart.mpr)
  have act : ∀ x, rev x ≠ x ↔ x.val ∈ dartSet g := by
    intro x
    exact ⟨fun hx => by_contra fun h => hx (rest x h),
      fun hx e => twin_ne _ ((hrev _ hx).symm.trans (congrArg Fin.val e))⟩
  have inv : ∀ x, rev (rev x) = x := by
    intro x
    by_cases hx : x.val ∈ dartSet g
    · have h' : (rev x).val ∈ dartSet g := by rw [hrev _ hx, twin_dart]; exact hx
      apply Fin.ext
      rw [hrev _ h', hrev _ hx, twin_twin]
    · rw [rest _ hx, rest _ hx]
  let M : CombinatorialMap (Fin (2*g.edges.length + 2*n)) :=
    ⟨rot, rev, inv, fun x hx => fixed _ (mt (act x).mpr (not_not.mpr hx))⟩
  have active : ∀ x, x ∈ M.darts ↔ x.val ∈ dartSet g := act
  have index : Set.BijOn Fin.val M.darts ↑(dartSet g) := by
    refine ⟨fun _ h => (active _).mp h, Fin.val_injective.injOn, ?_⟩
    intro a ha
    exact ⟨⟨a, (in_dartSet.mp ha).trans_le (Nat.le_add_right _ _)⟩,
      (active _).mpr ha, rfl⟩
  refine ⟨M, ?_, ⟨⟨Fin.val, index, h.1, ?_, fun _ h => hrev _ ((active _).mp h),
    fun _ h => hrot _ ((active _).mp h)⟩⟩⟩
  · refine ⟨fun i => ⟨2*g.edges.length + i.val, by omega⟩,
      fun i => ⟨2*g.edges.length + n + i.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      apply Fin.ext
      have := congrArg Fin.val h
      simp only [Fin.mk.injEq] at h
      omega
    · intro i j h
      apply Fin.ext
      simp only [Fin.mk.injEq] at h
      omega
    · intro i j h
      simp only [Fin.mk.injEq] at h
      omega
    · intro i
      rw [active, in_dartSet]
      simp
    · intro i
      rw [active, in_dartSet]
      simp only
      omega
  · intro v hv
    obtain ⟨a, ha, e⟩ := any_source h hn _ hv
    obtain ⟨x, hx, rfl⟩ := index.surjOn ha
    exact ⟨x, hx, e⟩

end
end CoopMinimumFaces
