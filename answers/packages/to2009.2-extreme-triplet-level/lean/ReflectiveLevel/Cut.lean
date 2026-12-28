module

public import ReflectiveLevel.Frame

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

def Closed (E : V → V → Prop) (z : V) : Prop :=
  ∀ ⦃x y⦄, E x y → Path E z y → y ≠ z → Path E z x

def Interior (E : V → V → Prop) (z v : V) := Path E z v ∧ v ≠ z

lemma to_skip (p : Path E a b) (ne : ¬ Path E y b) : Path (Skip E x y) a b := by
  induction p with
  | refl => exact .refl
  | @tail u v _ e ih =>
    have nu : ¬ Path E y u := fun q => ne (.tail q e)
    refine .tail (ih nu) ⟨.inl e,?_⟩
    rintro (⟨_,rfl⟩|⟨rfl,_⟩)
    · exact ne .refl
    exact nu .refl

lemma from_skip (p : Path E a b) (ne : ¬ Path E a x) : Path (Skip E x y) a b := by
  induction p with
  | refl => exact .refl
  | @tail u v p e ih =>
    refine .tail ih ⟨.inl e,?_⟩
    rintro (⟨rfl,_⟩|⟨_,rfl⟩)
    · exact ne p
    exact ne (.tail p e)

lemma cut_or_ring (g : Frame E ρ) (e : E x y) : Closed E y ∨ Ring E x y := by
  by_cases h : Closed E y
  · exact .inl h
  unfold Closed at h
  push Not at h
  obtain ⟨a,b,ab,yb,ne,na⟩ := h
  have nx : ¬ Path E y x := dag_edge g.dag e
  have xr : Path (Skip E x y) x ρ := path_flip (fun _ _ t => skip_flip t) (to_skip (g.start e) nx)
  have ra : Path (Skip E x y) ρ a := to_skip (g.start ab) na
  have t : Skip E x y a b := ⟨.inl ab,fun p => p.elim (fun z => ne z.2)
    (fun z => na (z.1.symm ▸ (.refl : Path E y y)))⟩
  have by' : Path (Skip E x y) b y := path_flip (fun _ _ z => skip_flip z) (from_skip yb nx)
  exact .inr ⟨.inl e,xr.trans ((ra.tail t).trans by')⟩

def Gate (E : V → V → Prop) (v : V) : Prop := Closed E v ∧ One (Inp E v)

lemma closed_or_ring (g : Frame E ρ) (e : E x y) : Gate E y ∨ Ring E x y := by
  rcases cut_or_ring g e with c|r
  · by_cases h : One (Inp E y)
    · exact .inl ⟨c,h⟩
    have other : ∃ w, E w y ∧ w ≠ x := by
      by_contra! no
      exact h (fun _ _ p q => (no _ p).trans (no _ q).symm)
    obtain ⟨w,wy,ne⟩ := other
    have a : Path (Skip E x y) x ρ := path_flip (fun _ _ z => skip_flip z)
      (to_skip (g.start e) (dag_edge g.dag e))
    have b : Path (Skip E x y) ρ w := to_skip (g.start wy) (dag_edge g.dag wy)
    exact .inr ⟨.inl e,(a.trans b).tail ⟨.inl wy,fun z => z.elim
      (fun t => ne t.1) (fun t => dag_ne g.dag wy t.1)⟩⟩
  exact .inr r

lemma closed_iff_edge (c : Gate E z) (nx : ¬ Gate E x) (e : E u x) :
    Path E z u ↔ Path E z x := by
  exact ⟨fun t => .tail t e,fun t => c.1 e t (fun eq => nx (eq.symm ▸ c))⟩

lemma same_block [Fintype V] (g : Frame E ρ) (u : Path E ρ x) (v : Path E ρ y)
    (same : ∀ z, Gate E z → (Path E z x ↔ Path E z y)) : Path (Ring E) x y := by
  induction eq : depth E x + depth E y using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases xy : Path E x y
    · by_cases yx : Path E y x
      · rw [dag_anti g.dag xy yx]
      have nc : ¬ Gate E y := fun c => yx ((same _ c).mpr .refl)
      rcases v.cases_tail with rfl|⟨w,p,e⟩
      · exact (yx u).elim
      have t := depth_inc g.dag e
      have path := ih (depth E x + depth E w) (by omega) u p
        (fun z c => (same z c).trans (closed_iff_edge c nc e).symm) rfl
      exact .tail path ((closed_or_ring g e).resolve_left nc)
    have nc : ¬ Gate E x := fun c => xy ((same _ c).mp .refl)
    rcases u.cases_tail with rfl|⟨w,p,e⟩
    · exact (xy v).elim
    have t := depth_inc g.dag e
    have path := ih (depth E w + depth E y) (by omega) p v
      (fun z c => (closed_iff_edge c nc e).trans (same z c)) rfl
    exact .head (ring_flip ((closed_or_ring g e).resolve_left nc)) path

lemma join_live (g : Frame E ρ) (h : Join E v) : Path E ρ v := by
  obtain ⟨u,_,e,_⟩ := fail_one h
  exact (g.start e).tail e

lemma separating_cut [Fintype V] (g : Frame E ρ) (c : Cap E k) (high : k < mass E) :
    ∃ z, Gate E z ∧ (∃ a, Join E a ∧ Interior E z a) ∧
      ∃ b, Join E b ∧ ¬ Interior E z b := by
  by_contra no
  have eq : ∀ ⦃z a b⦄, Gate E z → Join E a → Join E b →
      Interior E z a → Interior E z b :=
    fun z a b d p q r => by_contra (fun t => no ⟨z,d,⟨a,p,r⟩,b,q,t⟩)
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le k) high)
  have ju := mem_joins.mp hu
  apply high.not_ge
  refine le_trans (card_le_card fun v hv => ?_) (c u)
  have jv := mem_joins.mp hv
  refine mem_region.mpr ⟨jv,same_block g (join_live g ju) (join_live g jv) ?_⟩
  intro z d
  have aux {a b} (p : Join E a) (q : Join E b) (r : Path E z a) : Path E z b := by
    by_cases az : a = z
    · subst a
      exact (p d.2).elim
    exact (eq d p q ⟨r,az⟩).1
  exact ⟨aux ju jv,aux jv ju⟩

end ReflectiveLevel
