module
public import ArityThreshold.Joins
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {n : ℕ} {M : Net n} {a b c d p q u v z t : Fin M.size} {X : Finset (Fin n)}
    {E F : Edges M.size} {x y : Fin n}

variable {k : ℕ}

def inside {n : ℕ} (M : Net n) := univ \ univ.image M.leaf

theorem inside_card (N : Net k) (i : Function.Injective N.leaf) :
    (inside N).card = N.size - k := by
  unfold inside
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ i]
  simp

theorem card_local {N : Net k} {e : Fin k ↪ Fin n}
    (d : Subnet M e N) (hx : X = univ.image e) :
    ((inside M).filter (Seen M X)).card ≤ (inside N).card := by
  obtain ⟨s,F,dom,_,red,f,_,lf,img⟩ := d
  have sub : (inside M).filter (Seen M X) ⊆ (inside N).image f := by
    intro v hv
    obtain ⟨i,seen⟩ := mem_filter.mp hv
    have parent : ∀ x ∈ X, Hit M.edge M.root (M.leaf x) s := by
      intro x hx'
      rw [hx] at hx'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hx'
      rcases dom x with h|h|h
      · rw [h]; exact hit_start _ _ _
      · rw [h]; exact hit_end _ _ _
      exact fun p => h p.2.2
    have eq : hull M X s = fun a b => Reach M.edge s a ∧ M.edge a b ∧
        ∃ i, Reach M.edge b (M.leaf (e i)) := by
      funext a b; simp [hull,hx]
    rw [← eq] at red
    obtain ⟨u,vu⟩ : ∃ u, v = f u := by
      rcases seen s parent F red with ⟨p,g⟩|⟨q,g⟩
      · obtain ⟨_,u,_,h,_⟩ := (img p v).mp g
        exact ⟨_,h⟩
      obtain ⟨u,_,h,_⟩ := (img v q).mp g
      exact ⟨_,h⟩
    refine mem_image.mpr ⟨u,mem_sdiff.mpr ⟨mem_univ _,?_⟩,vu.symm⟩
    intro bad
    obtain ⟨y,_,e⟩ := mem_image.mp bad
    exact (mem_sdiff.mp i).2 (mem_image.mpr ⟨_,mem_univ _,(lf y).symm.trans
      ((congrArg f e).trans vu.symm)⟩)
  exact (card_le_card sub).trans card_image_le

theorem card_at_vertex (m : Reduced M) (hk : 2 ≤ k) (kn : k ≤ n)
    (hv : v ∈ inside M) :
    (n-2).choose (k-2) ≤ ((univ.powersetCard k).filter fun X => Seen M X v).card := by
  have int (i) : M.leaf i ≠ v := fun e =>
    (mem_sdiff.mp hv).2 (mem_image.mpr ⟨_,mem_univ _,e⟩)
  obtain ⟨x,y,w⟩ := vertex_visible _ m v int
  have cap : ({x,y} : Finset (Fin n)).card ≤ 2 := by
    by_cases eq : x = y <;> simp [eq]
  obtain ⟨A,s,sz⟩ := exists_superset_card_eq cap (by simpa using hk.trans kn)
  let B := (univ \ A).powersetCard (k-2)
  have eq : B.card = (n-2).choose (k-2) := by
    unfold B
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),sz]; simp
  rw [← eq]
  have d {U} (hu : U ∈ B) : Disjoint U A := by
    exact disjoint_left.mpr fun _ i => (mem_sdiff.mp ((mem_powersetCard.mp hu).1 i)).2
  apply card_le_card_of_injOn (fun U => U ∪ A)
  · intro U hu
    obtain ⟨_,e⟩ := mem_powersetCard.mp hu
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
      w _ (mem_union_right _ (s (by simp))) (mem_union_right _ (s (by simp)))⟩
    rw [card_union_of_disjoint (d hu),sz,e]
    omega
  intro U hu V hv e
  have inj : ∀ Y ∈ B, (Y ∪ A) \ A = Y := by
    intro Y hy
    ext j
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp (d hy) h⟩⟩
  exact (inj U hu).symm.trans ((congrArg (fun Y => Y \ A) e).trans (inj V hv))

theorem deck_bound {n k : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : Reduced M) (d : Deck M T) (hk : 2 ≤ k) (kn : k ≤ n)
    (l : Function.Injective M.leaf)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf) :
    (M.size-n) * (n-2).choose (k-2) ≤ ∑ X ∈ univ.powersetCard k, ((T X).size-k) := by
  let B : Finset (Finset (Fin n)) := univ.powersetCard k
  rw [← inside_card M l]
  calc
    _ = ∑ _v ∈ inside M, (n-2).choose (k-2) := by simp
    _ ≤ ∑ v ∈ inside M, (B.filter fun X => Seen M X v).card :=
        sum_le_sum (fun _ hv => card_at_vertex m hk kn hv)
    _ = ∑ X ∈ B, ((inside M).filter (Seen M X)).card := by
        have count {α : Type} (U : Finset α) (p : α → Prop) :
            (U.filter p).card = ∑ u ∈ U, (if p u then 1 else 0) := by
          rw [← sum_filter]
          simp
        simp only [count]
        rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro X hx
      obtain ⟨e,z,s⟩ := d X hx
      rw [← inside_card _ (lt X hx)]
      exact card_local s z

end ArityThreshold
