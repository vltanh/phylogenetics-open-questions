module

public import ExplicitCover.General

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Raw

/-- `lem:normalize` Effective cuts give the unique reachable stable rooted network. -/
theorem Proof.play (N : Network) (h : N.Rooted) (p : Pick) (e : Pick)
    (c : N.cut p = some e) :
    (N.trim e).Moves (N.play p) ∧ (N.play p).Stable ∧ (N.play p).Rooted ∧
    ∀ Q, (N.trim e).Moves Q → Q.Stable → Q = N.play p := by
  obtain ⟨u,v⟩ := Network.cut_witness c
  have b := Network.trim_rooted_general (x := e.1) (y := e.2) h u v
  have i : (N.trim e).nodes.card ≤ N.nodes.card := card_le_card (N.trim_below e).nodes
  obtain ⟨d,s⟩ := Network.contract_normal b i
  rw [Network.play,c]
  exact ⟨d,s,d.rooted b,fun _ a t => a.unique d t s⟩

/-- `lem:wide` A simple graph of arbitrary degree has the same certificate bound. -/
theorem Proof.general_certificate {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) :
    N.General F f m t k ↔
    ∃ C : Finset (List Pick), C.card ≤ min k F.card ∧
      (∀ S ∈ C, N.AllowedRow t S ∧ S.length ≤ N.arcs.card) ∧
      ∀ i ∈ F, ∃ S ∈ C, N.Hit (f i) S (m i) := by
  classical
  constructor
  · rintro ⟨D,d,w,a⟩
    choose! s hs good using a
    have sub : F.image s ⊆ D := by
      intro S hS
      obtain ⟨i,z,rfl⟩ := mem_image.mp hS
      exact hs _ z
    refine ⟨F.image s,le_min ((card_le_card sub).trans d) card_image_le,
      fun S hS => ⟨w _ (sub hS),Network.general_size (w _ (sub hS)).2.1⟩,?_⟩
    exact fun i hi => ⟨_,mem_image_of_mem s hi,good i hi⟩
  rintro ⟨C,c,j,z⟩
  exact ⟨C,c.trans (min_le_left ..),fun S hS => (j S hS).1,z⟩

/-- `lem:wideverify` The certificate check uses deterministic suppression at every degree. -/
theorem Proof.general_verify {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) (C : Finset (List Pick)) :
    N.verify F f m t k C = true ↔ C.card ≤ min k F.card ∧
      (∀ S ∈ C, N.AllowedRow t S) ∧ ∀ i ∈ F, ∃ S ∈ C, N.Hit (f i) S (m i) := by
  simp only [Network.verify,decide_eq_true_eq,Network.pass_general,Network.Hit]

/-- `thm:widesearch` Exact budget decision for explicitly supplied targets without degree bounds. -/
theorem Proof.general_search {α : Type} (N : Network) (F : Finset α) (f : α → Network)
    (m : α → Bool) (t : Bool) (k : ℕ) :
    N.search F f m t k = true ↔ N.General F f m t k := by
  simp only [Network.search,decide_eq_true_eq,filter_nonempty_iff,Proof.general_certificate,Proof.general_verify]
  constructor
  · rintro ⟨_,_,C,e,a,b,c⟩
    refine ⟨C,a,fun S hS => ⟨b S hS,?_⟩,c⟩
    exact (Network.words_iff.mp (mem_filter.mp ((mem_powersetCard.mp e).1 hS)).1).1
  rintro ⟨C,a,b,c⟩
  refine ⟨C.card,mem_range.mpr (Nat.lt_succ_of_le a),C,
    mem_powersetCard.mpr ⟨?_,rfl⟩,a,fun S hS => (b S hS).1,c⟩
  intro S hS
  obtain ⟨q,z⟩ := b S hS
  exact mem_filter.mpr ⟨Network.words_iff.mpr ⟨z,fun p h => (q.1.1 p h).2⟩,
    (Network.pass_general N t S).mpr q⟩

/-- `cor:models` Specialization of the arbitrary-degree problem to binary input. -/
theorem Proof.specialize {α : Type} (N : Network) (h : N.Binary) (F : Finset α) (f : α → Network)
    (d : ∀ i ∈ F, (f i).Binary) (m : α → Bool) (t : Bool) (k : ℕ) :
    N.General F f m t k ↔ N.Entries F f m t k := by
  exact (Proof.general_search N F f m t k).symm.trans (Proof.search N h F f d m t k)

end ExplicitCover
