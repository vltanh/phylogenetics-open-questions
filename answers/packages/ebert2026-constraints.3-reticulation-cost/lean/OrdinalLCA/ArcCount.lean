module

public import OrdinalLCA.BlockGraph

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Routing

variable {n k : ℕ} {G : Setup n k} {a b : V G} {x y : Fin n}

def group (G : Setup n k) (i : Fin k) := univ.filter fun a => G.block a = i
def slice (G : Setup n k) (i : Fin k) := univ.filter fun a => block G a = i

lemma slice_card {s : ℕ} {i : Fin k} (hs : (group G i).card ≤ s) :
    (slice G i).card ≤ s + 2*2^s := by
  let W := group G i
  let fn : V G → Fin n ⊕ (Finset (Fin n) × Bool) := fun a => match a with
    | .inl a => .inl a
    | .inr p => .inr p.val.2
  have hi : (slice G i).card ≤ (W.disjSum (W.powerset ×ˢ univ : Finset (_ × Bool))).card := by
    refine card_le_card_of_injOn fn ?_ ?_
    · intro a ha
      have h := (mem_filter.mp ha).2
      cases a with
      | inl a => exact mem_disjSum.mpr (.inl ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩)
      | inr p =>
        refine mem_disjSum.mpr (.inr ⟨p.val.2,
          mem_product.mpr ⟨mem_powerset.mpr ?_, mem_univ _⟩, rfl⟩)
        exact fun _ hy => mem_filter.mpr ⟨mem_univ _, (owner_group (a := .inr p) hy).trans h⟩
    intro a ha b hb he
    have hh := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    cases a <;> cases b <;> simp only [fn, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he ⊢
    · exact he
    · exact Subtype.ext (Prod.ext hh he)
  simp only [card_disjSum, card_product, card_powerset, card_univ, Fintype.card_bool] at hi
  refine hi.trans (Nat.add_le_add hs ?_)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hs)

def gates (G : Setup n k) (i : Fin k) (x : Fin n) :=
  univ.filter fun a => block G a = i ∧ gateway G x a

lemma mixed {i : Fin k} {p : Hub G} (h : Sum.inl y ∈ gates G i x)
    (t : Sum.inr p ∈ gates G i x) : False := by
  obtain ⟨hy, hy'⟩ := (mem_filter.mp h).2
  obtain ⟨hp, hp'⟩ := (mem_filter.mp t).2
  change G.block y = i at hy
  change p.val.1 = i at hp
  simp only [gateway, hy] at hy'
  simp only [gateway, hp] at hp'
  exact p.property.2.1 (by rw [hp']; exact ⟨y, hy'⟩)

lemma gates_card (hs : sound G) (i : Fin k) (x : Fin n) :
    (gates G i x).card ≤ 2 := by
  let bit : V G → Bool := fun a => match a with
    | .inl _ => false
    | .inr p => p.val.2.2
  rw [← Fintype.card_bool, ← card_univ]
  refine card_le_card_of_injOn bit (fun _ _ => mem_univ _) ?_
  intro a ha b hb he
  obtain ⟨ha₁, ha₂⟩ := (mem_filter.mp ha).2
  obtain ⟨hb₁, hb₂⟩ := (mem_filter.mp hb).2
  cases a <;> cases b
  · simp only [block] at ha₁ hb₁
    simp only [gateway, ha₁, hb₁] at ha₂ hb₂
    exact congrArg Sum.inl ((ha₂.2 _ hb₂.1).eq (hb₂.2 _ ha₂.1) hs.1)
  · exact False.elim (mixed ha hb)
  · exact False.elim (mixed hb ha)
  · simp only [block] at ha₁ hb₁
    simp only [gateway, ha₁, hb₁] at ha₂ hb₂
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (ha₁.trans hb₁.symm)
      (Prod.ext (ha₂.trans hb₂.symm) he)))

def guarded (G : Setup n k) : Finset (V G × V G) :=
  univ.biUnion fun a => {Sum.inl a} ×ˢ ((G.keep a).image Sum.inl)

def localEdges (G : Setup n k) (i : Fin k) : Finset (V G × V G) :=
  (slice G i ×ˢ slice G i) ∪ univ.biUnion fun x => gates G i x ×ˢ {Sum.inl x}

def cover (G : Setup n k) :=
  guarded G ∪ univ.biUnion (localEdges G)

lemma covered (he : arc G a b) : (a,b) ∈ cover G := by
  rcases he with he | he | he
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨block G a, mem_univ _, mem_union_left _ ?_⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩,
      mem_filter.mpr ⟨mem_univ _, he.1.symm⟩⟩
  · cases b with
    | inl x =>
      apply mem_union_right
      refine mem_biUnion.mpr ⟨block G a, mem_univ _, mem_union_right _ ?_⟩
      exact mem_biUnion.mpr ⟨x, mem_univ _, mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, rfl, he⟩, mem_singleton_self _⟩⟩
    | inr _ => exact False.elim he
  · cases a with
    | inl a =>
      cases b with
      | inl x =>
        exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_univ _,
          mem_product.mpr ⟨mem_singleton_self _, mem_image_of_mem _ he⟩⟩)
      | inr _ => exact False.elim he
    | inr _ => exact False.elim he

lemma join_bound {d r : ℕ} {A : Type} (f : Fin d → Finset A)
    (hf : ∀ i, (f i).card ≤ r) :
    (univ.biUnion f).card ≤ d*r := by
  have := card_biUnion_le.trans (sum_le_sum (s := univ) fun i _ => hf i)
  simpa using this

lemma cover_size (hs : sound G) {s : ℕ} (hb : ∀ i, (group G i).card ≤ s) :
    (cover G).card ≤ 2*n + k * ((s + 2*2^s)^2 + 2*n) := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (join_bound _ (fun i => ?_)))
  · rw [mul_comm]
    refine join_bound _ fun a => ?_
    rw [card_product, card_singleton, one_mul]
    exact card_image_le.trans (hs.2.1 a)
  · refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [card_product, sq]
      exact Nat.mul_le_mul (slice_card (hb i)) (slice_card (hb i))
    rw [mul_comm]
    refine join_bound _ fun x => ?_
    rw [card_product, card_singleton, mul_one]
    exact gates_card hs _ _

lemma mass_cover {m : ℕ} (e : V G ≃ Fin m) : branchMass (translate e) ≤ (cover G).card := by
  refine (sum_le_sum (s := univ) (fun v _ => Nat.sub_le (indegree (translate e) v) 1)).trans ?_
  unfold indegree
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun uv => (e.symm uv.2, e.symm uv.1)) ?_ ?_
  · intro v hv
    exact covered (of_decide_eq_true (mem_filter.mp (mem_sigma.mp hv).2).2)
  intro a _ b _ he
  exact Sigma.ext (e.symm.injective (congrArg Prod.snd he))
    (heq_of_eq (e.symm.injective (congrArg Prod.fst he)))


end Routing
end OrdinalLCA
