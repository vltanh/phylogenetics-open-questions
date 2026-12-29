module

public import RawDeck.Witness

@[expose] public section

namespace RawDeck

theorem IsIso.total {e : Equiv.Perm ℕ} {G H : Diagram} (he : IsIso e G H) :
    (allParents G).map e = allParents H := by
  have hc : (coreParents G).map e = coreParents H := by
    unfold coreParents
    rw [map_sum]
    apply Finset.sum_bij (fun v _ => e v)
    · intro v hv; exact (he.vertices v).mp hv
    · intro a ha b hb hab; exact e.injective hab
    · intro b hb
      refine ⟨e.symm b,?_,by simp⟩
      exact (he.vertices _).mpr (by simpa using hb)
    · intro v hv; exact he.parents v hv
  have hl : (leafParents G).map e = leafParents H := by
    unfold leafParents
    rw [map_sum]
    apply Finset.sum_congr he.labels
    intro x hx
    have hp := he.leafParent x (he.labels.symm ▸ hx)
    simpa only [Multiset.map_singleton] using congrArg (fun v => ({v} : Multiset ℕ)) hp
  simp [allParents,Multiset.map_add,hc,hl]

theorem IsIso.indegree {e : Equiv.Perm ℕ} {G H : Diagram} (he : IsIso e G H)
    {v : ℕ} (hv : v ∈ G.vertices) : indegree G v = indegree H (e v) := by
  simpa only [RawDeck.indegree, Multiset.card_map] using congrArg Multiset.card (he.parents v hv)

theorem IsIso.outdegree {e : Equiv.Perm ℕ} {G H : Diagram} (he : IsIso e G H)
    (v : ℕ) : outdegree G v = outdegree H (e v) := by
  unfold RawDeck.outdegree
  rw [← he.total,count_map_perm]

theorem IsIso.siblings {e : Equiv.Perm ℕ} {G H : Diagram} (he : IsIso e G H)
    {x y : ℕ} (hx : x ∈ G.labels) (hy : y ∈ G.labels) :
    Siblings G x y ↔ Siblings H x y := by
  unfold Siblings
  rw [← he.leafParent x hx,← he.leafParent y hy,e.injective.eq_iff]

theorem map_congr_on (s : Multiset ℕ) (f g : ℕ → ℕ)
    (h : ∀ v ∈ s, f v = g v) : s.map f = s.map g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons]
    rw [h a (by simp)]
    congr 1
    exact ih (by intro v hv; exact h v (by simp [hv]))

theorem map_fixed (s : Multiset ℕ) (f : ℕ → ℕ)
    (h : ∀ v ∈ s, f v = v) : s.map f = s := by
  simpa using map_congr_on s f id h

theorem extend_permutation (e : Equiv.Perm ℕ) (A B : Finset ℕ) (p q : ℕ)
    (he : ∀ v, v ∈ A ↔ e v ∈ B) (hp : p ∉ A) (hq : q ∉ B) :
    ∃ f : Equiv.Perm ℕ, f p = q ∧
      (∀ v ∈ A, f v = e v) ∧
      (∀ v, v ∈ insert p A ↔ f v ∈ insert q B) := by
  let f := e.trans (Equiv.swap (e p) q)
  have hep : e p ∉ B := by simpa only [← he p] using hp
  refine ⟨f,by simp [f],?_,?_⟩
  · intro v hv
    have hvp : v ≠ p := by intro hh; subst v; exact hp hv
    have hvep : e v ≠ e p := fun hh => hvp (e.injective hh)
    have hvq : e v ≠ q := by
      intro hh
      exact hq (hh ▸ (he v).mp hv)
    simp [f,Equiv.swap_apply_def,hvep,hvq]
  · intro v
    by_cases hvp : v = p
    · subst v; simp [f]
    · have hvep : e v ≠ e p := fun hh => hvp (e.injective hh)
      by_cases hvq : e v = q
      · have hnv : v ∉ A := by
          intro hv
          exact hq (hvq ▸ (he v).mp hv)
        have hepq : e p ≠ q := by
          intro hh
          exact hvep (hvq.trans hh.symm)
        simp [f,hvp,hvq,hnv,hep,hepq]
      · simpa [f,Equiv.swap_apply_def,hvp,hvep,hvq] using he v

theorem lift_retained {G H : Diagram} {e : Equiv.Perm ℕ} {x : ℕ}
    (_hG : Valid G) (_hH : Valid H) (hl : G.labels = H.labels)
    (hg : ¬ suppresses G x) (hh : ¬ suppresses H x)
    (he : IsIso e (card G x) (card H x))
    (hp : e (G.leafParent x) = H.leafParent x) : IsIso e G H := by
  refine ⟨?_,hl,?_,?_⟩
  · intro v; simpa [card,hg,hh] using he.vertices v
  · intro v hv
    have hvc : v ∈ (card G x).vertices := by simpa [card,hg] using hv
    have hvh : e v ∈ H.vertices := by
      simpa [card,hh] using (he.vertices v).mp hvc
    simpa [card,hg,hh,hv,hvh] using he.parents v hvc
  · intro y hy
    by_cases hyx : y = x
    · subst y; exact hp
    · have hyc : y ∈ (card G x).labels := by simp [card,hy,hyx]
      simpa [card,hg,hh] using he.leafParent y hyc

theorem two_children_shape (G : Diagram) {x y : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hxy : x ≠ y)
    (hsib : Siblings G x y) (ho : outdegree G (G.leafParent x) = 2) :
    (∀ v ∈ G.vertices, G.leafParent x ∉ G.parents v) ∧
    (∀ z ∈ G.labels, G.leafParent z = G.leafParent x ↔ z = x ∨ z = y) := by
  let p := G.leafParent x
  change outdegree G p = 2 at ho
  have hsub : ({x,y} : Finset ℕ) ⊆ children G p := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [child_mem,hx,p]
    · have he : z = y := Finset.mem_singleton.mp hz
      subst z
      simp [child_mem,hy,show G.leafParent y = p from hsib.symm]
  have hlo : 2 ≤ (children G p).card := by
    have h := Finset.card_le_card hsub
    simpa [hxy] using h
  have hhi := children_le G p
  have hcard : (children G p).card = 2 := by omega
  have heq : children G p = {x,y} :=
    (Finset.eq_of_subset_of_card_le hsub (by simpa [hxy] using hcard.le)).symm
  have hz : (coreParents G).count p = 0 := by
    have ht : outdegree G p = (coreParents G).count p + (children G p).card := by
      simp [outdegree,allParents,leaf_count]
    omega
  refine ⟨?_,?_⟩
  · intro v hv
    have hle : (G.parents v).count p ≤ (coreParents G).count p := by
      rw [coreParents,count_sum]
      exact Finset.single_le_sum (f := fun u => (G.parents u).count p)
        (fun _ _ => Nat.zero_le _) hv
    change p ∉ G.parents v
    exact Multiset.count_eq_zero.mp (by omega)
  · intro z hz
    have hc : z ∈ children G p ↔ G.leafParent z = p := by simp [child_mem,hz]
    rw [heq] at hc
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hc.symm

theorem sibling_card_parents (G : Diagram) (_hG : Valid G) {x y v : ℕ}
    (hx : x ∈ G.labels) (hy : y ∈ G.labels) (hxy : x ≠ y)
    (hsib : Siblings G x y) (hs : suppresses G x)
    (hv : v ∈ G.vertices) (hvp : v ≠ G.leafParent x) :
    (card G x).parents v = G.parents v := by
  have hnone := (two_children_shape G hx hy hxy hsib hs.2).1 v hv
  have hfix : (G.parents v).map
      (redirect (G.leafParent x) (predecessor G (G.leafParent x))) = G.parents v := by
    apply map_fixed
    intro u hu
    have hne : u ≠ G.leafParent x := by intro hh; subst u; exact hnone hu
    simp [redirect,hne]
  simpa [card,hs,hv,hvp] using hfix

end RawDeck
