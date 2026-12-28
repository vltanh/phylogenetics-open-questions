module

public import BlobQueries.Displayed

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}

variable {u v w x y z : V} {P Q : Finset V} {σ : Switch N}

variable {Y A : Finset α} {U : V → Prop}

theorem Model.Active.mono (hv : N.Active Y v) (h : Reaches N.toDAG u v) :
    N.Active Y u := by
  obtain ⟨a, ha, hw⟩ := hv
  exact ⟨a, ha, h.trans hw⟩

theorem Model.Boundary.opposite (h : N.Boundary Y U) :
    N.Boundary Y (fun x => ¬U x) := by
  obtain ⟨u, v, e, h, hn, hu⟩ := h
  exact ⟨u, v, e, h, fun eq => hn (not_iff_not.mp eq),
    fun _ _ e' h' neq => hu _ _ e' h' (fun he => neq he.not)⟩

theorem colour_route (h : ∀ x y, N.edge x y → N.Active Y y → ¬(U x ↔ U y) → y = v)
    (p : Walk N.toDAG x y P) (hy : N.Active Y y) (hn : ∀ z ∈ P, z ≠ x → z ≠ v) :
    U x ↔ U y := by
  induction p with
  | base => rfl
  | @step a b _ p e ih =>
    have hne : x ≠ b := ne_of_apply_ne N.rank (Nat.ne_of_lt (p.le.trans_lt (N.rises e)))
    have hnb := hn b (mem_insert_self _ _) hne.symm
    have hab : U a ↔ U b := by
      by_contra hne'
      exact hnb (h _ _ e hy hne')
    exact (ih (hy.mono (.single e)) (fun z hz => hn z (mem_insert_of_mem hz))).trans hab

theorem boundary_support (h : N.Boundary Y U) (hroot : ¬U N.root) (σ : Switch N) :
    ∃ v, ∀ a ∈ Y, Reaches σ.graph v (N.taxon a) ↔ U (N.taxon a) := by
  obtain ⟨u, v, e, hv, hne, hu⟩ := h
  have he := fun x y hxy hy hdiff => (hu x y hxy hy hdiff).2
  have hnu : ¬U u := by
    obtain ⟨P, p⟩ := N.root_reaches u
    have hn (z) (hz : z ∈ P) (_ : z ≠ N.root) : z ≠ v :=
      ne_of_apply_ne N.rank (Nat.ne_of_lt ((p.ranks hz).2.1.trans_lt (N.rises e)))
    exact (colour_route he p (hv.mono (.single e)) hn).not.mp hroot
  have huv : U v := by
    by_contra hnv
    exact hne (iff_of_false hnu hnv)
  refine ⟨v, fun a ha => ?_⟩
  have hw : N.Active Y (N.taxon a) := ⟨a, ha, .refl _ _⟩
  constructor
  · rintro ⟨_, p⟩
    exact (colour_route he (Switch.forget p) hw (fun _ _ hn => hn)).mp huv
  intro ht
  obtain ⟨P, p⟩ := σ.root_reaches (N.taxon a)
  have hm : v ∈ P := by
    by_contra hn
    exact hroot ((colour_route he (Switch.forget p) hw
      (fun _ hz _ e' => hn (e' ▸ hz))).mpr ht)
  exact p.suffix_path hm

variable [DecidableEq α]

theorem Model.Split.common (h : N.Split Y A) : N.Common Y A := by
  refine ⟨h.sub, h.pos, h.neg, fun σ => ?_⟩
  obtain ⟨U, hu, he⟩ := h.cut
  by_cases hr : U N.root
  · obtain ⟨v, hv⟩ := boundary_support hu.opposite (not_not.mpr hr) σ
    exact ⟨v, .inr fun a ha => (hv a ha).trans (he a ha).not⟩
  obtain ⟨v, hv⟩ := boundary_support hu hr σ
  exact ⟨v, .inl fun a ha => (hv a ha).trans (he a ha)⟩

end BlobQueries.Network
