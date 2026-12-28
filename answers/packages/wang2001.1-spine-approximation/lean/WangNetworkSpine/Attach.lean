module

public import WangNetworkSpine.Spine
public import WangNetworkSpine.Laminar

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h : ℕ} {M : Matrix n m} {P Q R : Sites m}
  {F S U : Finset (Sites m)} {A : Sites m}

variable {B C J x y : Sites m} {cs : List (Sites m)}
  {T Y : Finset (Sites m)}


variable {parts : Finset (Sites m)}


def Prepared (M : Matrix n m) (A : Sites m) (k : ℕ) :=
  ∃ S, Can S (projections M A) k ∧ projections M A ⊆ S ∧ ∀ p ∈ S, p ⊆ A

def Base (M : Matrix n m) (A C B : Sites m) :=
  B ∈ projections M A ∧ ∀ i ∈ componentUnion M C, M.row i ∩ A = B

lemma start_ready (M : Matrix n m) : Prepared M ∅ 0 := by
  have e : projections M ∅ = {∅} := by
    ext p
    simp only [mem_singleton,profile_iff,inter_empty]
    exact ⟨by rintro ⟨_,rfl⟩;rfl,fun h => ⟨M.zeroRow,h.symm⟩⟩
  exact ⟨{∅},by rw [e];exact Can.start m,by rw [e],by simp⟩

lemma Base.split (t : Base M A C B) :
    liftRows B ((projections M C).erase ∅) ∪ (projections M A).erase B ⊆ projections M (A ∪ C) ∧
    projections M (A ∪ C) ⊆ liftRows B (projections M C) ∪ projections M A := by
  constructor
  · intro p h
    rcases mem_union.mp h with g|g
    · obtain ⟨x,u,rfl⟩ := mem_image.mp g
      obtain ⟨w,z⟩ := mem_erase.mp u
      obtain ⟨i,rfl⟩ := profile_iff.mp z
      have c : i ∈ componentUnion M C := by
        by_contra e
        exact w (fibre_iff.mp (fibre_zero.mpr e))
      exact profile_iff.mpr ⟨i,by rw [inter_union_distrib_left,t.2 _ c]⟩
    · obtain ⟨w,z⟩ := mem_erase.mp g
      obtain ⟨i,rfl⟩ := profile_iff.mp z
      have c : i ∉ componentUnion M C := fun d => w (t.2 _ d)
      exact profile_iff.mpr ⟨i,by
        rw [inter_union_distrib_left,fibre_iff.mp (fibre_zero.mpr c),union_empty]⟩
  · intro p h
    obtain ⟨i,rfl⟩ := profile_iff.mp h
    rw [inter_union_distrib_left]
    by_cases c : i ∈ componentUnion M C
    · rw [t.2 _ c]
      exact mem_union_left _ (in_lift (profile_mem M C i) B)
    · rw [fibre_iff.mp (fibre_zero.mpr c),union_empty]
      exact mem_union_right _ (profile_mem M A i)

lemma Base.lower_add (t : Base M A C B) (e : Disjoint A C) :
    (projections M A).card + (projections M C).card ≤
      (projections M (A ∪ C)).card + 2 := by
  have a : Disjoint B C := disjoint_of_subset_left (profile_subset t.1) e
  have d : Disjoint (liftRows B ((projections M C).erase ∅)) ((projections M A).erase B) := by
    refine disjoint_left.mpr ?_
    intro p k h
    obtain ⟨x,v,rfl⟩ := mem_image.mp k
    obtain ⟨w,l⟩ := mem_erase.mp v
    have y := profile_subset (mem_erase.mp h).2
    obtain ⟨i,b⟩ := ne_empty_iff_nonempty.mp w
    exact disjoint_left.mp e (y (mem_union_right _ b)) (profile_subset l b)
  have j := card_le_card t.split.1
  rw [card_union_of_disjoint d,lift_card a (fun _ h => profile_subset (mem_erase.mp h).2),
    card_erase_of_mem (Proof.zero_profile_member M C),card_erase_of_mem t.1] at j
  omega

lemma Prepared.extend (h : Prepared M A k) (e : Disjoint A C)
    (v : (componentUnion M C).Nonempty) (r : Base M A C B) :
    Prepared M (A ∪ C) (k + spineCost (projections M C)) := by
  obtain ⟨S,t,y,b⟩ := h
  have l : limit S C ∅ := by
    intro p z i g
    obtain ⟨d,q⟩ := mem_inter.mp g
    exact False.elim (disjoint_left.mp e (b _ z d) q)
  have v' := disjoint_of_subset_left (profile_subset r.1) e
  obtain ⟨U,w,a,g⟩ := t.spine v' (y r.1) l (Proof.zero_profile_member M C)
    (fun _ q => profile_subset q) (chain_lb v)
  refine ⟨U,w.weaken r.split.1,r.split.2.trans ((union_subset_union_right y).trans a),?_⟩
  intro p z
  rcases mem_insert.mp (g z) with rfl|d
  · exact union_subset_union_left (profile_subset r.1)
  rcases mem_union.mp d with i|i
  · obtain ⟨x,j,rfl⟩ := mem_image.mp i
    exact union_subset_union (profile_subset r.1) (profile_subset j)
  · exact (b _ i).trans subset_union_left

lemma Prepared.complete (h : Prepared M univ k) : Achievable M k := by
  obtain ⟨S,t,y,_⟩ := h
  exact t.finish (fun i => y (by simpa using profile_mem M univ i)) (fun _ h => by
    simpa using profile_iff.mp h)

end
end WangNetworkSpineChallenge
