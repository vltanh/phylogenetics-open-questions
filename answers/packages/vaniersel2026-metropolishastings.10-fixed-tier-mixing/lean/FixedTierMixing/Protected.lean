module

public import FixedTierMixing.Branches

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {C : ArcBag} {L : Finset ℕ} {p t q m c a : ℕ}

lemma move_live (move : MarkerMove C p t q m c a L) (x : ℕ)
    (xt : x ≠ t) (xm : x ≠ m)
    (live : Live (C + arc p t + arc t m + arc t c + arc q a) L x) :
    Live (C + arc p c + arc q t + arc t m + arc t a) L x := by
  let A := C + arc p t + arc t m + arc t c + arc q a
  let B := C + arc p c + arc q t + arc t m + arc t a
  let f (x : ℕ) := if x = t ∨ x = m then p else x
  have stay (y) (h : y ≠ t ∧ y ≠ m) : f y = y := ite_eq_right (not_or.mpr h)
  have fp := stay p (move.slots _ (by simp))
  have fq := stay q (move.slots _ (by simp))
  have fc := stay c (move.slots _ (by simp))
  have fa := stay a (move.slots _ (by simp))
  have fm : f m = p := ite_eq_left (.inr rfl)
  have ft : f t = p := ite_eq_left (.inl rfl)
  have morph (i j) (e : (i,j) ∈ A) : Directed B (f i) (f j) := by
    simp only [A,arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at e
    rcases e with (((e|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
    · have hi : i ≠ t ∧ i ≠ m := ⟨fun h => move.free _ (h ▸ e),fun h => move.left _ (h ▸ e)⟩
      have hj : j ≠ t ∧ j ≠ m :=
        ⟨fun h => move.unoccupied _ (h ▸ e),fun h => move.tip _ (h ▸ e)⟩
      rw [stay i hi,stay j hj]
      exact .next (.refl _) (by simp [B,e])
    · rw [fp,ft]; exact .refl _
    · rw [ft,fm]; exact .refl _
    · rw [ft,fc]; exact .next (.refl _) (by simp [B,arc])
    · rw [fq,fa]
      have e₁ : (i,t) ∈ B := by simp [B,arc]
      exact .next (.next (.refl _) e₁) (by simp [B,arc])
  obtain ⟨y,hy,reach⟩ := live
  have step := directed_map f morph reach
  have ht : y ≠ t := fun e => move.split (e ▸ hy)
  have hm : y ≠ m := fun e => move.marker (e ▸ hy)
  rw [stay _ ⟨xt,xm⟩,stay _ ⟨ht,hm⟩] at step
  exact ⟨y,hy,step⟩

/-- `lem:protected` -/
theorem preserve_fork (C : ArcBag) (L : Finset ℕ) (p t q m c a w : ℕ)
    (move : MarkerMove C p t q m c a L)
    (live : Fork (C + arc p t + arc t m + arc t c + arc q a) L w) :
    Fork (C + arc p c + arc q t + arc t m + arc t a) L w := by
  let A := C + arc p t + arc t m + arc t c + arc q a
  have hp := move.slots p (by simp)
  have hq := move.slots q (by simp)
  have marker : ¬ Live A L m := by
    apply dead_tip _ move.marker
    intro y
    simp [A,arc,move.left y,Ne.symm hp.2,Ne.symm move.distinct,Ne.symm hq.2]
  have ne : w ≠ t := by
    intro e
    subst w
    exact marker (live _ (by simp [arc]))
  intro y hy
  simp only [arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at hy
  rcases hy with (((e|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · have ht : y ≠ t := fun h => move.unoccupied w (h ▸ e)
    have hm : y ≠ m := fun h => move.tip w (h ▸ e)
    exact move_live move y ht hm (live _ (by simp [e]))
  · obtain ⟨j,e,h⟩ := live_child move.split (live t (by simp [arc]))
    have eq : j = y := by
      simp [arc,move.free j,Ne.symm hp.1,Ne.symm hq.1] at e
      exact e.resolve_left (fun r => marker (r ▸ h))
    subst j
    have pair := move.slots y (by simp)
    exact move_live move y pair.1 pair.2 h
  · exact ⟨a,move.anchor,.next (.refl _) (by simp [arc])⟩
  · exact False.elim (ne rfl)
  · exact False.elim (ne rfl)

end FixedTierMixing.Proof
