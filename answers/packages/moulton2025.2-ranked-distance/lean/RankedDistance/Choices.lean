module
public import RankedDistance.Diamond
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

def collapse (C F : Cover n) := insert (F.biUnion id) (C \ F)
def fork (C F : Cover n) (B : Cluster n) :=
  (C \ F) ∪ ((F.erase B).image (fun A => A ∪ B))

theorem collapse_pair (C : Cover n) (A B : Cluster n) :
    collapse C {A,B} = merge C A B := by
  have y : ({A,B} : Cover n).biUnion id = A ∪ B := by simp
  ext U
  simp only [collapse,y,mem_insert,mem_sdiff,mem_singleton,mem_merge]
  tauto

theorem fork_triple (C : Cover n) (A B H : Cluster n) (l : A ≠ B) (r : B ≠ H) :
    fork C {A,B,H} B = ternary C A B H := by
  have y : ({A,B,H} : Cover n).erase B = {A,H} := by
    ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    grind
  have z : ({A,H} : Cover n).image (fun U => U ∪ B) = {A ∪ B,B ∪ H} := by
    simp [union_comm H B]
  ext U
  simp only [fork,y,z,mem_union,mem_insert,mem_sdiff,mem_singleton,ternary,mem_erase]
  tauto

theorem markers.survival (m : markers C) (s : Step C P) (a : A ∈ C)
    (b : B ∈ P) (l : B ⊆ A) : B = A := by
  obtain ⟨H,F,t⟩ := s.fans
  rw [t.2.2.2] at b
  obtain ⟨U,j,rfl⟩ := mem_image.mp b
  have h : U ⊆ fan H F U := fun _ i => fan_mem.mpr (.inl i)
  have e := m.le (mem_erase.mp j).2 a (h.trans l)
  exact Subset.antisymm l (by rw [← e];exact h)

theorem markers.no_return (m : markers C) (s : Step C P) (t : Step P D) :
    C \ P ⊆ C \ D := by
  intro U i
  obtain ⟨a,b⟩ := mem_sdiff.mp i
  refine mem_sdiff.mpr ⟨a,?_⟩
  intro y
  obtain ⟨B,F,f⟩ := t.fans
  rw [f.2.2.2] at y
  obtain ⟨V,l,rfl⟩ := mem_image.mp y
  have w := (mem_erase.mp l).2
  have e := m.survival s a w (fun _ i => fan_mem.mpr (.inl i))
  exact b (e ▸ w)

theorem Step.removed (s : Step C D) : (C \ D).card ≤ 3 := by
  rcases s with ⟨A,a,B,b,l,rfl⟩|⟨A,a,B,b,H,h,l,r,k,rfl⟩
  · have y : C \ merge C A B ⊆ {A,B} := by
      intro U i
      simp only [mem_sdiff,mem_merge] at i
      simp only [mem_insert,mem_singleton]
      tauto
    exact (card_le_card y).trans (by simp [l])
  have y : C \ ternary C A B H ⊆ {A,B,H} := by
    intro U i
    simp only [mem_sdiff,ternary,mem_insert,mem_erase] at i
    simp only [mem_insert,mem_singleton]
    tauto
  exact (card_le_card y).trans (by simp [l,r,k])

def options (C W : Cover n) : Finset (Cover n) :=
  ((W.powersetCard 2).image (collapse C)) ∪
    (W.powersetCard 3).biUnion fun F => F.image (fork C F)

theorem markers.options (m : markers C) (s : Step C P) (t : Step P D) :
    P ∈ RankedDistance.options C (C \ D) := by
  have g := m.no_return s t
  rcases s with ⟨A,a,B,b,l,rfl⟩|⟨A,a,B,b,H,h,l,r,k,rfl⟩
  · have y : ({A,B} : Cover n) ⊆ C \ merge C A B := by
      have f := m.novel a b l
      have j : A ≠ A ∪ B := fun e => f (e ▸ a)
      have i : B ≠ A ∪ B := fun e => f (e ▸ b)
      exact insert_subset (mem_sdiff.mpr ⟨a,by simp [mem_merge,j]⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨b,by simp [mem_merge,i]⟩))
    exact mem_union_left _ (mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨y.trans g,by simp [l]⟩,
      collapse_pair _ _ _⟩)
  have ex {U : Cluster n} (z : U ∈ C) : U ≠ A ∪ B ∧ U ≠ B ∪ H :=
    ⟨fun e => m.novel a b l (e ▸ z),fun e => m.novel b h r (e ▸ z)⟩
  have y : ({A,B,H} : Cover n) ⊆ C \ ternary C A B H := by
    refine insert_subset (mem_sdiff.mpr ⟨a,?_⟩)
      (insert_subset (mem_sdiff.mpr ⟨b,?_⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨h,?_⟩)))
    · simp [ternary,(ex a).1,(ex a).2]
    · simp [ternary,(ex b).1,(ex b).2]
    simp [ternary,(ex h).1,(ex h).2]
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_powersetCard.mpr ⟨y.trans g,by simp [l,r,k]⟩,
    mem_image.mpr ⟨B,by simp,fork_triple _ _ _ _ l r⟩⟩)

theorem options_bound (C W : Cover n) (l : W.card ≤ 6) : (options C W).card ≤ 75 := by
  apply (card_union_le _ _).trans
  refine (Nat.add_le_add card_image_le card_biUnion_le).trans ?_
  have b : (∑ F ∈ W.powersetCard 3, (F.image (fork C F)).card) ≤ (W.powersetCard 3).card * 3 := by
    calc
      _ ≤ ∑ _ ∈ W.powersetCard 3, 3 :=
        sum_le_sum fun _ h => card_image_le.trans (mem_powersetCard.mp h).2.le
      _ = _ := by simp
  refine (Nat.add_le_add_left b _).trans ?_
  rw [card_powersetCard,card_powersetCard]
  exact (Nat.add_le_add (Nat.choose_le_choose 2 l)
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose 3 l))).trans (by decide)

theorem local_branching {n : ℕ} (C D : Cover n)
    (priv : ∀ A ∈ C, ∃ a ∈ A, ∀ H ∈ C, a ∈ H → H = A) :
    (Finset.univ.filter (fun M : Cover n => Step C M ∧ Step M D)).card ≤ 75 := by
  let S := Finset.univ.filter (fun M : Cover n => Step C M ∧ Step M D)
  change S.card ≤ 75
  rcases S.eq_empty_or_nonempty with h|⟨P,i⟩
  · simp [h]
  obtain ⟨s,t⟩ := (mem_filter.mp i).2
  have h : C \ D ⊆ (C \ P) ∪ (P \ D) := by
    intro U u
    simp only [mem_sdiff,mem_union] at *
    tauto
  have l := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add s.removed t.removed))
  have m : markers C := priv
  apply le_trans _ (options_bound C (C \ D) l)
  exact card_le_card fun _ a => m.options (mem_filter.mp a).2.1 (mem_filter.mp a).2.2

end RankedDistance
