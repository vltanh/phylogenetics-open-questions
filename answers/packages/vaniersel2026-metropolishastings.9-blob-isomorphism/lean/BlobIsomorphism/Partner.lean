module

public import BlobIsomorphism.Rank
public import BlobIsomorphism.PartnerDefs

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

open scoped Classical

variable {V : Type} [Finite V] {G : Network V} {p q : V}
  {A : V → V → ℕ} {d : V → ℕ} {S : Set V} {x y : V}

private lemma entering (h : Partner G p q A d) (hs : S.Nonempty)
    (ho : ¬(p ∈ S ∧ q ∈ S)) :
    ∃ u ∈ S, ∃ v ∉ S, (∀ z ∈ S, d u ≤ d z) ∧
      (0 < A v u ∨ rootLink p q u v) ∧ Adj G u v := by
  obtain ⟨u, hu⟩ := Set.Finite.exists_minimalFor d S (Set.toFinite _) hs
  have hv : ∃ v ∉ S, 0 < A v u ∨ rootLink p q u v := by
    by_cases hp : u = p
    · subst u
      exact ⟨q, fun hq => ho ⟨hu.1, hq⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    by_cases hq : u = q
    · subst u
      exact ⟨p, fun hh => ho ⟨hh, hu.1⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨v, hv⟩ := h.parent u hp hq
    exact ⟨v, fun hh => not_lt_of_ge (hu.le hh) (h.order _ _ hv), Or.inl hv⟩
  obtain ⟨v, hv, he⟩ := hv
  refine ⟨u, hu.1, v, hv, fun _ hz => hu.le hz, he, mult_adj ?_⟩
  rw [h.suppress u v (fun e => hv (e ▸ hu.1))]
  rcases he with he | he
  · omega
  · rw [ite_eq_left he]
    omega

lemma partner_connected (h : Partner G p q A d) : Connected G := by
  intro S hs ht
  by_cases hp : p ∈ S
  · obtain ⟨u, hu, v, hv, _, _, he⟩ := entering h ht (fun hh => hh.1 hp)
    exact ⟨v, not_not.mp hv, u, hu, adj_swap he⟩
  · obtain ⟨u, hu, v, hv, _, _, he⟩ := entering h hs (fun hh => hp hh.1)
    exact ⟨u, hu, v, hv, he⟩

omit [Finite V] in
private lemma ordinary_edge (h : Partner G p q A d) (he : 0 < A x y) : Adj G x y := by
  apply mult_adj
  rw [h.suppress x y (fun e => (h.order x y he).ne (congrArg d e))]
  omega

omit [Finite V] in
private lemma mult_swap (h : Partner G p q A d) (hxy : x ≠ y) :
    multiplicity G x y = multiplicity G y x := by
  rw [h.suppress x y hxy, h.suppress y x hxy.symm, Nat.add_comm (A x y)]
  have hc : rootLink p q x y ↔ rootLink p q y x := by
    unfold rootLink
    constructor <;> rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  simp only [hc]

private lemma single_entry (h : Partner G p q A d) (s : Side G S x y)
    (hm : multiplicity G x y = 1) (ho : ¬(p ∈ S ∧ q ∈ S)) :
    A x y = 0 ∧ (G.edge y x).2 = 0 := by
  obtain ⟨u, hu, v, hv, hd, he, ha⟩ := entering h ⟨x, s.inside⟩ ho
  obtain ⟨rfl, rfl⟩ := s.unique u hu v hv ha
  have hn : u ≠ v := fun h => hv (h ▸ hu)
  rw [h.suppress _ _ hn] at hm
  have hparent (w : V) (hw : 0 < A w u) : w = v := by
    have hout : w ∉ S := fun h' => not_lt_of_ge (hd w h') (h.order w u hw)
    exact (s.unique u hu w hout (adj_swap (ordinary_edge h hw))).2
  by_cases link : rootLink p q u v
  · rw [ite_eq_left link] at hm
    refine ⟨by omega, ?_⟩
    by_contra! hg
    have hroot : u = p ∨ u = q := link.imp And.left And.left
    have hpq : p ≠ q := by
      rcases link with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn
      · exact hn.symm
    obtain ⟨w, hw⟩ := h.secondRoot v u (Nat.pos_of_ne_zero hg) hroot hpq
    rw [hparent w hw] at hw
    omega
  · rw [ite_eq_right link] at hm
    have hvu := he.resolve_right link
    refine ⟨by omega, ?_⟩
    by_contra! hg
    have h₁ : u ≠ p := by
      intro hp
      have hq : q ∉ S := fun hq => ho ⟨hp ▸ hu, hq⟩
      have hqu : Adj G u q := by
        apply mult_adj
        rw [h.suppress u q (fun he => hq (he ▸ hu)), ite_eq_left (show rootLink p q u q from
          Or.inl ⟨hp, rfl⟩)]
        omega
      exact link (Or.inl ⟨hp, (s.unique _ hu _ hq hqu).2.symm⟩)
    have h₂ : u ≠ q := by
      intro hq
      have hp : p ∉ S := fun hp => ho ⟨hp, hq ▸ hu⟩
      have hpu : Adj G u p := by
        apply mult_adj
        rw [h.suppress u p (fun he => hp (he ▸ hu)), ite_eq_left (show rootLink p q u p from
          Or.inr ⟨hq, rfl⟩)]
        omega
      exact link (Or.inr ⟨hq, (s.unique _ hu _ hp hpu).2.symm⟩)
    obtain ⟨w, hw, he⟩ := h.second v u (Nat.pos_of_ne_zero hg) h₁ h₂ v (by omega)
    exact hw (hparent w he)

private lemma absent_forward (h : Partner G p q A d) (s : Side G S x y)
    (hm : multiplicity G x y = 1) : (G.edge x y).2 = 0 := by
  have hxy : x ≠ y := fun e => s.outside (e ▸ s.inside)
  by_cases h' : p ∈ Sᶜ ∧ q ∈ Sᶜ
  · by_contra he
    have hz := (single_entry h s hm (fun h'' => h'.1 h''.1)).1
    rcases h.direction _ _ hxy (Nat.pos_of_ne_zero he) with hv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact h'.1 s.inside
    · exact h'.2 s.inside
  · exact (single_entry h (swap_side s) ((mult_swap h hxy).symm.trans hm) h').2

/-- A single occurrence crossing a cut must be an undirected edge. -/
theorem cut_undirected {V : Type} [Finite V] {G : Network V}
    {p q x y : V} {A : V → V → ℕ} {d : V → ℕ} {S : Set V}
    (h : Partner G p q A d) (s : Side G S x y) (hm : multiplicity G x y = 1) :
    G.edge x y = (1, 0) ∧ G.edge y x = (1, 0) := by
  have hxy : x ≠ y := fun e => s.outside (e ▸ s.inside)
  have hm' := (mult_swap h hxy).symm.trans hm
  have hf := absent_forward h s hm
  have hb := absent_forward h (swap_side s) hm'
  rw [multiplicity, ite_eq_right hxy] at hm
  rw [multiplicity, ite_eq_right hxy.symm] at hm'
  exact ⟨Prod.ext (by dsimp; omega) hf, Prod.ext (by dsimp; omega) hb⟩

/-- Every taxon-free bridge side contains the same root child. -/
theorem common_pole {V : Type} [Finite V] {G : Network V}
    {p q x y a : V} {A : V → V → ℕ} {d : V → ℕ} {S : Set V}
    (h : Partner G p q A d) (s : Bridge G a S x y) (he : taxa G S = ∅) :
    p ∈ S := by
  by_contra hn
  have hxy : x ≠ y := fun e => s.outside (e ▸ s.inside)
  have hm : multiplicity G x y = 1 := by
    rw [multiplicity, ite_eq_right hxy, s.forward, s.backward]
    rfl
  obtain ⟨v, hv⟩ := Set.Finite.exists_maximalFor d S (Set.toFinite _) ⟨x, s.inside⟩
  have ht : G.label v = none := by
    by_contra hh
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hh
    have hs : k ∈ taxa G S := ⟨v, hv.1, hk⟩
    rw [he] at hs
    exact hs
  obtain ⟨u, hu⟩ := h.child v ht
  have ho : u ∉ S := fun hh => not_lt_of_ge (hv.le hh) (h.order _ _ hu)
  obtain ⟨rfl, rfl⟩ := s.unique _ hv.1 _ ho (ordinary_edge h hu)
  exact Nat.ne_of_gt hu (single_entry h s.toSide hm (fun h' => hn h'.1)).1

/-- Rooted-partner data imply all the network laws used by the reduction. -/
theorem partner_laws {V : Type} [Finite V] {G : Network V} {a : V}
    (hg : Input G a) : Binary G a := by
  obtain ⟨p, q, A, d, h⟩ := hg.partner
  exact ⟨⟨partner_connected h, hg.anchor, hg.unique,
    ⟨p, fun _ _ _ s e => common_pole h s e⟩⟩, hg.symm, hg.branch, hg.taxon,
    fun _ _ _ s e => cut_undirected h s e⟩

end BlobIsomorphismProof
