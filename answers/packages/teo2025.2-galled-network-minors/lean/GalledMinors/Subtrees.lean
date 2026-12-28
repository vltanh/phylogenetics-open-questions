module

public import GalledMinors.WidthDefs

@[expose] public section
namespace GalledMinors

noncomputable section

theorem hit_splice {V : Type} (l r : Bags V) (b c : Finset V) (P : Finset V → Prop) :
    hit (.splice l r b c) P ↔ hit l P ∨ hit r P := by
  constructor
  · rintro ⟨x,hx,hp⟩
    rcases hx with h|h
    · exact Or.inl ⟨x,h,hp⟩
    · exact Or.inr ⟨x,h,hp⟩
  · rintro (⟨x,hx,hp⟩|⟨x,hx,hp⟩)
    · exact ⟨x,Or.inl hx,hp⟩
    · exact ⟨x,Or.inr hx,hp⟩

theorem overlap_parts {V : Type} (l r : Bags V) (b c : Finset V)
    (hl : linked (.splice l r b c)) (P Q : Finset V → Prop)
    (hp : runs (.splice l r b c) P) (hq : runs (.splice l r b c) Q)
    (ho : hit (.splice l r b c) (fun x => P x ∧ Q x)) :
    (hit l P → hit l Q → hit l (fun x => P x ∧ Q x)) ∧
    (hit r P → hit r Q → hit r (fun x => P x ∧ Q x)) := by
  rcases (hit_splice _ _ _ _ _).mp ho with h|h
  · refine ⟨fun _ _ => h,?_⟩
    obtain ⟨x,hx,hp',hq'⟩ := h
    exact fun hu hv => ⟨c,hl.2.2.2,(hp.2.2 ⟨x,hx,hp'⟩ hu).2,(hq.2.2 ⟨x,hx,hq'⟩ hv).2⟩
  · refine ⟨?_,fun _ _ => h⟩
    obtain ⟨x,hx,hp',hq'⟩ := h
    exact fun hu hv => ⟨b,hl.2.2.1,(hp.2.2 hu ⟨x,hx,hp'⟩).1,(hq.2.2 hv ⟨x,hx,hq'⟩).1⟩

theorem runs_union {V : Type} (t : Bags V) (h : linked t) (P Q : Finset V → Prop)
    (hp : runs t P) (hq : runs t Q)
    (ho : hit t P → hit t Q → hit t (fun x => P x ∧ Q x)) :
    runs t (fun x => P x ∨ Q x) := by
  induction t with
  | tip b => trivial
  | splice l r b c il ir =>
    have overall := overlap_parts l r b c h P Q hp hq
    refine ⟨il h.1 hp.1 hq.1 ?_,ir h.2.1 hp.2.1 hq.2.1 ?_,?_⟩
    · intro h₁ h₂
      apply (overall (ho ((hit_splice _ _ _ _ _).mpr (Or.inl h₁))
        ((hit_splice _ _ _ _ _).mpr (Or.inl h₂)))).1 h₁ h₂
    · intro h₁ h₂
      apply (overall (ho ((hit_splice _ _ _ _ _).mpr (Or.inr h₁))
        ((hit_splice _ _ _ _ _).mpr (Or.inr h₂)))).2 h₁ h₂
    · rintro ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
      have hu (a : hit l P) (d : hit r P) : (P b ∨ Q b) ∧ (P c ∨ Q c) :=
        ⟨Or.inl (hp.2.2 a d).1,Or.inl (hp.2.2 a d).2⟩
      have hv (a : hit l Q) (d : hit r Q) : (P b ∨ Q b) ∧ (P c ∨ Q c) :=
        ⟨Or.inr (hq.2.2 a d).1,Or.inr (hq.2.2 a d).2⟩
      rcases hx' with hx'|hx' <;> rcases hy' with hy'|hy'
      · exact hu ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
      · obtain ⟨z,hz,hp',hq'⟩ := ho ⟨x,Or.inl hx,hx'⟩ ⟨y,Or.inr hy,hy'⟩
        rcases hz with hz|hz
        · exact hv ⟨z,hz,hq'⟩ ⟨y,hy,hy'⟩
        · exact hu ⟨x,hx,hx'⟩ ⟨z,hz,hp'⟩
      · obtain ⟨z,hz,hp',hq'⟩ := ho ⟨y,Or.inr hy,hy'⟩ ⟨x,Or.inl hx,hx'⟩
        rcases hz with hz|hz
        · exact hu ⟨z,hz,hp'⟩ ⟨y,hy,hy'⟩
        · exact hv ⟨x,hx,hx'⟩ ⟨z,hz,hq'⟩
      · exact hv ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩

theorem runs_of_pairs {V : Type} (t : Bags V) (P : Finset V → Prop)
    (h : ∀ b c, occurs t b → occurs t c → P b → P c →
      ∃ Q, runs t Q ∧ Q b ∧ Q c ∧ ∀ z, Q z → P z) : runs t P := by
  induction t with
  | tip b => trivial
  | splice l r b c il ir =>
    refine ⟨il ?_,ir ?_,?_⟩
    · intro x y hx hy a d
      obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := h x y (Or.inl hx) (Or.inl hy) a d
      exact ⟨Q,hQ.1,h₁,h₂,h₃⟩
    · intro x y hx hy a d
      obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := h x y (Or.inr hx) (Or.inr hy) a d
      exact ⟨Q,hQ.2.1,h₁,h₂,h₃⟩
    · rintro ⟨x,hx,a⟩ ⟨y,hy,d⟩
      obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := h x y (Or.inl hx) (Or.inr hy) a d
      have hh := hQ.2.2 ⟨x,hx,h₁⟩ ⟨y,hy,h₂⟩
      exact ⟨h₃ _ hh.1,h₃ _ hh.2⟩

theorem bag_helly {V I : Type} (t : Bags V) (h : linked t) (P : I → Finset V → Prop)
    (hc : ∀ i, runs t (P i)) (ho : ∀ i j, hit t (fun x => P i x ∧ P j x)) :
    ∃ b, occurs t b ∧ ∀ i, P i b := by
  induction t with
  | tip b =>
    refine ⟨b,rfl,?_⟩
    intro i
    obtain ⟨x,hx,hp,_⟩ := ho i i
    change b = x at hx
    exact hx.symm ▸ hp
  | splice l r b c il ir =>
    have overlap (i j : I) := overlap_parts l r b c h _ _ (hc i) (hc j) (ho i j)
    by_cases hall : ∀ i, hit l (P i)
    · obtain ⟨x,hx,ha⟩ := il h.1 (fun i => (hc i).1)
        (fun i j => (overlap i j).1 (hall i) (hall j))
      exact ⟨x,Or.inl hx,ha⟩
    · push Not at hall
      obtain ⟨i,hi⟩ := hall
      have hr (j : I) : hit r (P j) := by
        obtain ⟨x,hx,ha,hb⟩ := ho i j
        rcases hx with hx|hx
        · exact False.elim (hi ⟨x,hx,ha⟩)
        · exact ⟨x,hx,hb⟩
      obtain ⟨x,hx,ha⟩ := ir h.2.1 (fun j => (hc j).2.1)
        (fun j k => (overlap j k).2 (hr j) (hr k))
      exact ⟨x,Or.inr hx,ha⟩

end

end GalledMinors
