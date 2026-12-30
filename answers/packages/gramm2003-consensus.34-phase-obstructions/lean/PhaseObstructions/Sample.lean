module
public import PhaseObstructions.Diameter
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

theorem match_pair {a b c d u w : Bool}
    (hi : a ≠ c) (hj : b ≠ d) (hp : (a ^^ b) = (u ^^ w)) :
    (u,w) = (a,b) ∨ (u,w) = (c,d) := by
  by_cases h : u = a
  · subst u
    rw [Bool.xor_right_inj] at hp
    simp [hp]
  have e := bool_unique h (Ne.symm hi)
  subst u
  have q : w ≠ b := by
    rintro rfl
    exact hi (Bool.xor_left_inj.mp hp)
  rw [bool_unique q (Ne.symm hj)]
  exact .inr rfl

theorem sample_pair {T S : Finset (Ticket R)}
    (hf : fitsPhase rooted A V P) (hr : r ∈ V) (hi : A r i = none)
    (hj : A r j = none) (ne : i ≠ j)
    (ht : ∀ x ∈ T, x.1 ∈ U) (hT : projects A (heterozygous A r) T)
    (hs : S ⊆ T) (hv : ∀ x ∈ S, x.1 ∈ V) (hc : covers A (heterozygous A r) T S) :
    (∀ z ∈ T, seen rooted A V P i j (bit A z i,bit A z j)) ∨
    ∀ g, observed A P r i j g → inevitable rooted A U i j g := by
  have hit (x) (hx : x ∈ T) := hT x hx i (mem_het.mpr hi) j (mem_het.mpr hj) ne
  have h (x) (hx : x ∈ S) : seen rooted A V P i j (bit A x i,bit A x j) :=
    .inr ⟨_,hv _ hx,hit x (hs hx) P⟩
  rcases hc _ (mem_het.mpr hi) _ (mem_het.mpr hj) with a|⟨x,hx,y,hy,ii,jj⟩
  · left
    intro z hz
    obtain ⟨x,hx,xi,xj⟩ := a z hz
    rw [← xi,← xj]
    exact h _ hx
  right
  rintro ⟨u,w⟩ ho
  have e := flips hf hr hi hj ne (h _ hx) (h _ hy) ii jj
  have hp : (bit A x i ^^ bit A x j) = (P r i ^^ P r j) := by
    revert e
    cases P r i <;> cases P r j <;> cases bit A x i <;> cases bit A x j <;> decide
  rcases match_pair (u := u) (w := w) ii jj (hp.trans ((diag_obs hi hj).mp ho)) with he|he
  · rw [he]
    exact .inr ⟨_,ht x (hs hx),hit _ (hs hx)⟩
  rw [he]
  exact .inr ⟨_,ht y (hs hy),hit _ (hs hy)⟩

theorem propagate (hf : fitsPhase rooted A V P) (hvu : V ⊆ U) (hr : r ∈ V)
    (hi : A r i = none) (hj : A r j = none) (hij : i < j)
    (h : ∀ g, observed A P r i j g → inevitable rooted A U i j g)
    {g} (ho : seen rooted A V P i j g) : inevitable rooted A U i j g := by
  rcases ho with a|⟨s,hs,o⟩
  · exact .inl a
  by_cases hn : A s i ≠ none ∨ A s j ≠ none
  · exact .inr ⟨s,hvu hs,fun _ => static_obs hn o⟩
  push Not at hn
  exact h g ((diag_obs hi hj).mpr ((shared hf hij hr hi hj hs hn.1 hn.2).trans
    ((diag_obs hn.1 hn.2).mp o)))

theorem pick {α β : Type} [DecidableEq β] (B : Finset α) (f : α → β) :
    ∃ D ⊆ B, D.card ≤ (B.image f).card ∧ ∀ x ∈ B, ∃ y ∈ D, f y = f x := by
  have ex (b : ↥(B.image f)) := mem_image.mp b.property
  choose g h using ex
  refine ⟨(B.image f).attach.image g,?_,card_image_le.trans (by rw [card_attach]),?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact (h z).1
  intro x hx
  let z : ↥(B.image f) := ⟨f x,mem_image_of_mem _ hx⟩
  exact ⟨g z,mem_image_of_mem _ (mem_attach _ _),(h z).2⟩

end PhaseObstructions
