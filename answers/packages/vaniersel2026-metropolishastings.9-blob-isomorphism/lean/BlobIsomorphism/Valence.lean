module

public import BlobIsomorphism.Geometry

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V C : Type} {T : Table V C} {x y : V}

def incidenceEquiv (T : Table V C) (x : V) :
    Incidence T x ≃ Σ y, Fin (multiplicity T x y) where
  toFun d := ⟨d.val.1, d.val.2, d.property⟩
  invFun d := ⟨(d.fst, d.snd.val), d.snd.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite V] : Finite (Incidence T x) := by
  let : Fintype V := Fintype.ofFinite _
  exact Finite.of_injective _ (incidenceEquiv T x).injective

lemma mult_pos (ht : UndirectedSymm T) (e : Adj T x y) : 0 < multiplicity T x y := by
  by_contra! h
  unfold multiplicity at h
  rcases e with h' | h'
  · exact h' (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · have := ht y x
    exact h' (Prod.ext (by dsimp; omega) (by dsimp; omega))

lemma mult_adj (h : 0 < multiplicity T x y) : Adj T x y := by
  by_contra hn
  obtain ⟨h₁, h₂⟩ := not_or.mp hn
  rw [multiplicity, not_not.mp h₁, not_not.mp h₂] at h
  simp at h

lemma support_degree [Finite V] (ht : UndirectedSymm T) (x : V) :
    Nat.card (Neighbour T x) ≤ degree T x := by
  let f : Neighbour T x → Incidence T x :=
    fun u => ⟨(u.val, 0), mult_pos ht u.property.2⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun d : Incidence T x => d.val.1) h))

variable {G : Network V} {a : V} {i : Set Key}

lemma blob_mult (u v : Part G a i) :
    multiplicity (blob G a i) u v = multiplicity G u.val v.val := by
  classical
  by_cases h : u = v
  · subst v
    simp [multiplicity, blob]
  · simp [multiplicity, blob, h, Subtype.val_injective.ne h]

def incMap (u : Part G a i) (e : Incidence (blob G a i) u) : Incidence G u.val :=
  ⟨(e.val.1.val, e.val.2), by
    change e.val.2 < multiplicity G u.val e.val.1.val
    rw [← blob_mult]
    exact e.property⟩

lemma inc_inj (u : Part G a i) : Function.Injective (incMap u) := by
  intro x y he
  have hx := congrArg Subtype.val he
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hx)) (show x.val.2 = y.val.2 from congrArg (fun d : V × ℕ => d.2) hx))

lemma free_degree [Finite V] (hg : Binary G a) (u : Part G a i)
    (hu : ¬ marked ((blob G a i).label u)) : degree (blob G a i) u = 3 := by
  have h₁ : G.label u.val = none := by_contra fun h => hu (Or.inl h)
  have hsurj : Function.Surjective (incMap u) := by
    rintro ⟨⟨v, n⟩, hv⟩
    change n < multiplicity G u.val v at hv
    have hp : place G a u.val = place G a v := by
      by_contra h
      exact hu (Or.inr (external_pinned h (mult_adj (by omega))))
    let w : Part G a i := ⟨v, hp.symm.trans u.property⟩
    have hm : n < multiplicity (blob G a i) u w := by rw [blob_mult]; exact hv
    exact ⟨⟨(w, n), hm⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective (incMap u) ⟨inc_inj _, hsurj⟩)).trans
    (hg.branch _ h₁)

lemma degree_at_most (hg : Binary G a) (u : V) : degree G u ≤ 3 := by
  by_cases h : G.label u = none
  · exact (hg.branch _ h).le
  · exact le_trans (hg.taxon _ h) (by decide)

lemma marked_degree [Finite V] (hg : Binary G a) (u : Part G a i)
    (hu : marked ((blob G a i).label u)) : degree (blob G a i) u ≤ 2 := by
  rcases hu with hu | hu
  · exact le_trans (Nat.card_le_card_of_injective _ (inc_inj u))
      (le_trans (hg.taxon _ hu) (by decide))
  obtain ⟨v, he, hv⟩ := pinned_exterior hg.toProper hu
  let e : Incidence G u.val := ⟨(v, 0), mult_pos hg.symm he⟩
  have hne (t : Incidence (blob G a i) u) : incMap u t ≠ e := by
    intro ht
    have he : t.val.1.val = v := congrArg (fun d : Incidence G u.val => d.val.1) ht
    exact hv (u.property.trans ((he ▸ t.val.1.property : place G a v = i).symm))
  let f : Incidence (blob G a i) u ⊕ Unit → Incidence G u.val := Sum.elim (incMap u) (fun _ => e)
  have hinj : Function.Injective f := by
    rintro (t | ⟨⟩) (s | ⟨⟩) h
    · exact congrArg Sum.inl (inc_inj u h)
    · exact (hne t h).elim
    · exact (hne s h.symm).elim
    · rfl
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hc
  have ht := degree_at_most hg u.val
  unfold degree at *
  omega

lemma blob_trivalent [Finite V] (hg : Binary G a) (i : Set Key) : Trivalent (blob G a i) := by
  intro x
  exact le_trans (induced_degree Subtype.val Subtype.val_injective (fun _ _ => rfl) x)
    (le_trans (support_degree hg.symm _) (degree_at_most hg _))

lemma blob_seed [Finite V] (hg : Binary G a) (w : Part G a i) : Seed (blob G a i) marked := by
  obtain ⟨x, hx⟩ := blob_mark hg.toProper w
  exact ⟨x, hx, le_trans (support_degree (fun u v => hg.symm u.val v.val) x)
    (marked_degree hg x hx)⟩

end BlobIsomorphismProof
