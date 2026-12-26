module
public import StemShift.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StemShift
open Finset
open scoped Classical

variable {S T K V : Type}

theorem openCase (key : S → K) (id' : T → K) (image : S → T)
    (matchKey : ∀ p, id' (image p) = key p) (unique : Function.Injective id')
    (sep : S → S → Prop) (openMap : ∀ p q, sep p q → image p ≠ image q)
    (p q : S) (h : sep p q) : key p ≠ key q := by
  intro e
  exact openMap p q h (unique (by rw [matchKey, matchKey, e]))

theorem children (A : K → S) (B : K → T) (allA : Function.Surjective A)
    (allB : Function.Surjective B) (apart : ∀ p q, A p ≠ A q → B p ≠ B q)
    (fork : ∀ i j : T, i ≠ j → ∃ p q, B p = i ∧ B q = j ∧ A p ≠ A q) :
    ∃ f : S ≃ T, ∀ p, f (A p) = B p := by
  have rev : ∀ p q, B p = B q → A p = A q :=
    fun p q e => by_contra fun n => apart p q n e
  have forward (p q : K) (e : A p = A q) : B p = B q := by
    by_contra ne
    obtain ⟨u,v,hu,hv,h⟩ := fork _ _ ne
    exact h ((rev _ _ hu).trans (e.trans (rev _ _ hv).symm))
  choose g hg using allA
  let f := fun s => B (g s)
  have ok : ∀ p, f (A p) = B p := fun p => forward _ _ (hg _)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, ok⟩
  · intro i j h
    exact (hg i).symm.trans ((rev _ _ h).trans (hg j))
  intro j
  obtain ⟨p,hp⟩ := allB j
  exact ⟨A p,(ok p).trans hp⟩

theorem fixed (B : Block K) (b : ℝ) (hb : b ∈ B.tgt) :
    b ∈ B.src ∧ B.send b = b := by
  obtain ⟨k, hk⟩ := B.marker
  obtain ⟨a, ha, eq, x, hx, sum⟩ := (B.transfer k b hb 0).mp hk
  have e : a = b := by linarith [B.sign k x hx, B.order a ha]
  exact e ▸ (show a ∈ B.src ∧ B.send a = a from ⟨ha,eq.trans e.symm⟩)

theorem rows (B : Block K) (b : ℝ) (hb : b ∈ B.tgt) :
    0 ∈ shifts B b ∧ (∀ d ∈ shifts B b, 0 ≤ d) ∧
    ∀ k, adds (shifts B b) (B.left k) (B.right k) := by
  unfold shifts
  refine ⟨mem_image.mpr ⟨b, mem_filter.mpr (fixed B b hb), sub_self b⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    obtain ⟨hs,he⟩ := mem_filter.mp ha
    exact sub_nonneg.mpr (he ▸ B.order a hs)
  intro k y
  rw [B.transfer k b hb y]
  constructor
  · rintro ⟨a,ha,eq,x,hx,e⟩
    exact ⟨a-b, mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,eq⟩,rfl⟩,x,hx,by linarith⟩
  rintro ⟨d,hd,x,hx,e⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  obtain ⟨hs,eq⟩ := mem_filter.mp ha
  exact ⟨a,hs,eq,x,hx,by linarith⟩

end StemShift
