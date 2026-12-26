module
public import CrossingDeletion.Isolate
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {V L : Type} [DecidableEq V] {A B S T U W : Finset V} {x y : V} {f g : V → L} {k q : ℕ}

namespace Net
variable {G : Net V L}

theorem large (G : Net V L) (S B : Finset V) (parts : Finset (Finset V)) (k d q : ℕ)
    (h : G.connected S) (sub : B ⊆ S) (hb : B.card ≤ k)
    (hd : ∀ x ∈ B, (S.filter (G.adj x)).card ≤ d)
    (hp : ∀ A ∈ parts, G.block (S \ B) A)
    (sep : ∀ A ∈ parts, ∀ U ∈ parts, ∀ x ∈ A, x ∈ U → A = U)
    (cover : ∀ x ∈ S \ B, ∃ A ∈ parts, x ∈ A)
    (unique : ∀ A ∈ parts, ∀ U ∈ parts, q < A.card → q < U.card → A = U)
    (big : restBound k d q < S.card) :
    ∃ A ∈ parts, q < A.card ∧ (S \ A).card ≤ restBound k d q := by
  have bound := (blocks_bound G S B parts d h sub hd hp sep).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right d hb) 1)
  have u (R : Finset (Finset V)) (hr : R ⊆ parts) (small : ∀ A ∈ R, A.card ≤ q) :
      (B ∪ R.biUnion id).card ≤ restBound k d q := by
    have a : (∑ A ∈ R, A.card) ≤ R.card*q := by simpa using sum_le_sum small
    exact (card_union_le _ _).trans (Nat.add_le_add hb
      (card_biUnion_le.trans (a.trans (Nat.mul_le_mul_right q ((card_le_card hr).trans bound)))))
  have e : ∃ A ∈ parts, q < A.card := by
    by_contra! neg
    apply Nat.not_le.mpr big
    refine (card_le_card ?_).trans (u parts (Subset.refl _) neg)
    intro x hx
    by_cases z : x ∈ B
    · exact mem_union_left _ z
    exact mem_union_right _ (mem_biUnion.mpr (cover x (mem_sdiff.mpr ⟨hx,z⟩)))
  obtain ⟨A,hA,gt⟩ := e
  have others (U) (e : U ∈ parts.erase A) : U.card ≤ q := by
    obtain ⟨ne,hU⟩ := mem_erase.mp e
    exact le_of_not_gt (fun a => ne (unique _ hU _ hA a gt))
  refine ⟨A,hA,gt,(card_le_card ?_).trans (u _ (erase_subset _ _) others)⟩
  intro x hx
  obtain ⟨hx,n⟩ := mem_sdiff.mp hx
  by_cases z : x ∈ B
  · exact mem_union_left _ z
  obtain ⟨U,hU,e⟩ := cover x (mem_sdiff.mpr ⟨hx,z⟩)
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨U,mem_erase.mpr ⟨fun eq => n (eq ▸ e),hU⟩,e⟩)

theorem recursion_work (n s q : ℕ) (hs : q < s) (ht : q < n - s) :
    (s - q) + ((n - s + q) - q) = n - q ∧ q < n - s + q ∧ n - s + q < n := by
  omega

end Net
end CrossingDeletion
