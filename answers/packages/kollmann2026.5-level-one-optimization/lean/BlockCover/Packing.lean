module

public import BlockCover.Regular

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {Ω : Type} {F : Requests Ω} {a l n : ℕ}

lemma inject_bound {ι : Type} [Fintype ι] (test : Fin n → ι → Prop)
    (ex : ∀ j, ∃ i, test j i) (unique : ∀ i j k, test j i → test k i → j = k) :
    n ≤ Fintype.card ι := by
  choose g h using ex
  have inj : Function.Injective g := by
    intro j k eq
    exact unique (g k) j k (eq ▸ h j) (h k)
  simpa using Fintype.card_le_of_injective _ inj

lemma Grid.bound (p : Grid F a l) (q : F.Separate n) : n ≤ a*l := by
  obtain ⟨u,v,R,H,d⟩ := p
  obtain ⟨f,e,z⟩ := q
  let i₀ : Fin a := ⟨0,by omega⟩
  let k₀ : Fin l := ⟨0,by omega⟩
  let full (j k) := ∀ i b, f j (H i k b)
  let blocked (k) := ∃ j, full j k
  have pin (j i k b) (h : f j (H i k b)) (m : blocked k) : full j k := by
    obtain ⟨r,g⟩ := m
    have w := z _ j r h (g i b)
    exact w.symm ▸ g
  by_cases all : ∀ k, blocked k
  · let test (j) : Fin a ⊕ Fin l → Prop := Sum.elim (fun i => f j (R i k₀)) (full j)
    have ex (j) : ∃ i, test j i := by
      rcases d _ (e j) with ⟨i,k,_,r|⟨b,h⟩⟩|⟨k,h⟩
      · exact ⟨.inl i, r k₀⟩
      · exact ⟨.inr k, pin j i k b h (all k)⟩
      exact ⟨.inr k, h⟩
    refine (inject_bound test ex ?_).trans ?_
    · rintro (i|k) j r x y
      · exact z _ _ _ x y
      exact z _ _ _ (x i₀ true) (y i₀ true)
    simp
    nlinarith
  obtain ⟨t,o⟩ := not_forall.mp all
  let test (j) (s : Slot a l) :=
    (¬blocked s.2 ∧ f j (R s.1 s.2)) ∨ full j s.2
  have ex (j) : ∃ s, test j s := by
    rcases d _ (e j) with ⟨i,k,h,r|⟨b,g⟩⟩|⟨k,h⟩
    · exact ⟨(i,t),Or.inl ⟨o,r t⟩⟩
    · by_cases m : blocked k
      · exact ⟨(i,k),Or.inr (pin _ _ _ _ g m)⟩
      exact ⟨(i,k),Or.inl ⟨m,h⟩⟩
    exact ⟨(i₀,k),Or.inr h⟩
  refine (inject_bound test ex ?_).trans (by simp [Slot])
  rintro i j k (⟨m,x⟩|x) (⟨m',y⟩|y)
  · exact z _ _ _ x y
  · exact (m ⟨_,y⟩).elim
  · exact (m' ⟨_,x⟩).elim
  exact z _ _ _ (x i₀ true) (y i₀ true)

lemma Grid.pack {N : Network} {U : Finset Network} (h : N.Binary)
    (p : Grid (tasks N true) a l) (r : IncompatibleFamily N U) : U.card ≤ a*l := by
  let σ : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (by simp)).symm
  choose T t q e using fun i => (r.1 _ (σ i).property).representative h
  apply p.bound
  refine ⟨fun i w => Reduced N (T i) w.val true,fun i => ⟨_,t i,rfl⟩,?_⟩
  intro w i j x y
  have lift (k) (z : Reduced N (T k) w.val true) : ReducedFor N (σ k) w.val true := by
    have g := (q k).finish (e k) z.1
    exact ⟨g.1,fun c => (z.2 c).trans g.2⟩
  exact σ.injective (Subtype.ext (r.2 w.val w.property _ (σ i).property _ (σ j).property
    (lift i x) (lift j y)))

lemma Dual.separate (d : Dual F a l) : F.Separate (a*l) := by
  obtain ⟨slot,_,p,_⟩ := d
  choose f e h using fun i => p i true
  exact Requests.Separate.make f e (fun w i j x y =>
    (h _ w x).1.symm.trans (h _ w y).1) (by simp [Slot])

lemma realize {N : Network} {s : ℕ} (u : Supply N s) (k : (tasks N true).Separate n) :
    ∃ F : Finset Network, IncompatibleFamily N F ∧ F.card = n := by
  obtain ⟨f,g,d⟩ := k
  choose T t e using fun i => (show ∃ T, N.TreeDisplay T ∧
    f i = fun w => Reduced N T w.val true from g i)
  obtain ⟨r,m,h⟩ := u.plan
  have inj : Function.Injective T := by
    intro i j eq
    obtain ⟨a,z⟩ := h _ (t i)
    apply d ⟨r a,m a⟩ <;> rw [e]
    · exact z
    rw [← eq]
    exact z
  refine ⟨univ.image T,⟨?_,?_⟩,by simp [card_image_of_injective _ inj]⟩
  · intro M v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact (t i).displays u.binary
  intro S a U b V c x y
  obtain ⟨i,_,rfl⟩ := mem_image.mp b
  obtain ⟨j,_,rfl⟩ := mem_image.mp c
  exact congrArg T (d ⟨S,a⟩ i j (by rw [e];exact x) (by rw [e];exact y))

end Layers
end
end BlockCover
