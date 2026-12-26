module

public import OrdinalLCA.BlockDefs
public import OrdinalLCA.Base

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Routing

variable {n k : ℕ} {G : Setup n k} {a b : V G} {x y : Fin n}

lemma pred_iff {i : Fin k} :
    y ∈ predecessors G i x ↔ G.block y = i ∧ lt G x y := by
  simp [predecessors]

lemma owner_group (hy : y ∈ owners G a) : G.block y = block G a := by
  cases a with
  | inl a => simp [owners] at hy; exact congrArg _ hy
  | inr p =>
    obtain ⟨v, hv⟩ := p.property.2.2
    exact (pred_iff.mp (show y ∈ predecessors G p.val.1 v by rw [← hv]; exact hy)).1

lemma owned (a : V G) : (owners G a).Nonempty := by
  cases a with
  | inl a => exact singleton_nonempty _
  | inr p => exact p.property.1

lemma different (p : Hub G) (y : Fin n) : ∃ b ∈ p.val.2.1, b ≠ y := by
  by_contra! h
  obtain ⟨u, hu⟩ := p.property.1
  apply p.property.2.1
  refine ⟨u, hu, fun v hv => ?_⟩
  rw [(h u hu).trans (h v hv).symm]
  exact Below.refl _

lemma owner_lt {p : Hub G} (hy : y ∈ p.val.2.1) :
    owners G (.inl y) ⊂ owners G (.inr p) := by
  obtain ⟨v, hv, hne⟩ := different p y
  exact ⟨singleton_subset_iff.mpr hy, fun h => hne (mem_singleton.mp (h hv))⟩

lemma at_hub {p : Hub G} (hy : y ∈ p.val.2.1) :
    arc G (.inl y) (.inr p) := by
  exact .inl ⟨owner_group (a := .inr p) hy, owner_lt hy⟩

lemma gate_arc (hs : sound G) (h : arc G a (.inl x)) : ∀ y ∈ owners G a, lt G x y := by
  rcases h with h | h | h
  · exact h.2
  · cases a with
    | inl a =>
      intro y hy
      have he := mem_singleton.mp (show y ∈ ({a} : Finset _) from hy)
      subst y
      exact (pred_iff.mp (show gateway G x (.inl a) from h).1).2
    | inr p =>
      intro y hy
      exact (pred_iff.mp (show y ∈ predecessors G p.val.1 x by
        rw [← show p.val.2.1 = predecessors G p.val.1 x from h]; exact hy)).2
  · cases a with
    | inl a =>
      intro y hy
      have he := mem_singleton.mp (show y ∈ ({a} : Finset _) from hy)
      subst y
      exact hs.2.2.1 a x h
    | inr p => exact False.elim h

lemma hub_arc {p : Hub G} (h : arc G a (.inr p)) :
    owners G a ⊂ p.val.2.1 := by
  rcases h with h | h | h
  · exact h.2
  · exact False.elim h
  · cases a <;> exact False.elim h

lemma step (hs : sound G) (h : arc G a b) (hv : visible G x b) : visible G x a := by
  have hh : ∀ y ∈ owners G a, lt G x y := by
    cases b with
    | inl b =>
      intro y hy
      have hg := gate_arc hs h y hy
      have hb : Below G.E x b := hv
      exact ⟨hb.trans hg.1, fun he =>
        hg.2 (hg.1.eq (he ▸ hb) hs.1)⟩
    | inr p => exact fun y hy => hv y ((hub_arc h).1 hy)
  cases a with
  | inl a => exact (hh a (mem_singleton_self _)).1
  | inr p => exact hh

lemma to_old (hs : sound G) (h : Relation.ReflTransGen (arc G) a (.inl x)) : visible G x a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Below.refl _
  | head he _ ih => exact step hs he ih

lemma via (a : V G) (x : Fin n) (hl : ∀ y ∈ owners G a, lt G x y) :
    Relation.ReflTransGen (arc G) a (.inl x) := by
  let i := block G a
  let S := predecessors G i x
  have hsub : owners G a ⊆ S := fun _ hy => pred_iff.mpr ⟨owner_group hy, hl _ hy⟩
  by_cases h : hasLeast G S
  · obtain ⟨u, hu, hd⟩ := h
    have hi := (pred_iff.mp hu).1
    have hx : arc G (.inl u) (.inl x) := by
      apply Or.inr
      left
      change gateway G x (.inl u)
      simp only [gateway, hi]
      exact ⟨hu, hd⟩
    by_cases he : a = .inl u
    · rw [he]
      exact .single hx
    have hnext : arc G a (.inl u) := by
      refine .inl ⟨hi.symm, ?_⟩
      intro y hy
      refine ⟨hd _ (hsub hy), ?_⟩
      rintro rfl
      cases a with
      | inl z => exact he (congrArg Sum.inl (mem_singleton.mp hy).symm)
      | inr p =>
        exact p.property.2.1 ⟨u, hy, fun v hv => hd v (hsub hv)⟩
    exact Relation.ReflTransGen.tail (.single hnext) hx
  have hnon := (owned a).mono hsub
  let p : Hub G := ⟨(i, S, false), hnon, h, x, rfl⟩
  have hx : arc G (.inr p) (.inl x) := .inr (.inl rfl)
  by_cases he : S ⊆ owners G a
  · have heq := Subset.antisymm hsub he
    cases a with
    | inl z =>
      have heq' : S = {z} := heq.symm
      apply False.elim ∘ h
      rw [heq']
      exact ⟨z, mem_singleton_self z, fun b hb => by rw [mem_singleton.mp hb]; exact Below.refl _⟩
    | inr t => exact .single (.inr (.inl heq))
  have he' : arc G a (.inr p) := .inl ⟨rfl, hsub, he⟩
  exact Relation.ReflTransGen.tail (.single he') hx

lemma old_path (hs : sound G) :
    Relation.ReflTransGen (arc G) (.inl y) (.inl x) ↔ Below G.E x y := by
  refine ⟨fun h => to_old hs h, ?_⟩
  intro h
  by_cases he : x = y
  · rw [he]
  apply via
  intro z hz
  have hh : z = y := mem_singleton.mp hz
  subst z
  exact ⟨h, he⟩

end Routing
end OrdinalLCA
