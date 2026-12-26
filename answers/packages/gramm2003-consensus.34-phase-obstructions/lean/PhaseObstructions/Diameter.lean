module
public import PhaseObstructions.Profiles
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

variable {x y z : Ticket R} {H : Finset (Fin m)} {T : Finset (Ticket R)}

theorem endpoint {k : Fin m} (mx : (diff A H y z).card ≤ (diff A H x y).card)
    (hk : k ∈ diff A H y z) (kk : bit A x k = bit A y k) :
    ∃ i ∈ diff A H x y, bit A y i = bit A z i := by
  have hn : ¬ diff A H x y ⊆ diff A H y z := by
    intro hs
    exact (Nat.not_lt.mpr mx) (card_lt_card ((ssubset_iff_of_subset hs).mpr
      ⟨k,hk,fun h => (mem_filter.mp h).2 kk⟩))
  obtain ⟨i,hi,h⟩ := not_subset.mp hn
  exact ⟨i,hi,Classical.byContradiction fun h' => h (mem_filter.mpr ⟨(mem_filter.mp hi).1,h'⟩)⟩

theorem diameter (hl : localFit rooted A U 4) (hr : r ∈ U)
    (ht : ∀ x ∈ T, x.1 ∈ U) (hT : projects A (heterozygous A r) T)
    (hx : x ∈ T) (hy : y ∈ T)
    (hm : ∀ a ∈ T, ∀ b ∈ T, (diff A (heterozygous A r) a b).card ≤
      (diff A (heterozygous A r) x y).card)
    (hz : z ∈ T) {k : Fin m} (hk : k ∈ heterozygous A r) (kk : bit A x k = bit A y k) :
    bit A x k = bit A z k := by
  by_contra hn
  have xz : k ∈ diff A (heterozygous A r) x z := mem_filter.mpr ⟨hk,hn⟩
  have yz : k ∈ diff A (heterozygous A r) y z := mem_filter.mpr ⟨hk,kk ▸ hn⟩
  obtain ⟨i,hi,ii⟩ := endpoint (hm y hy z hz) yz kk
  have hs : diff A (heterozygous A r) x y = diff A (heterozygous A r) y x := by
    ext a
    simp [diff,ne_comm]
  have hh := hm x hx z hz
  rw [hs] at hh
  obtain ⟨j,hj,jj⟩ := endpoint hh xz kk.symm
  rw [← hs] at hj
  let W := ({r,x.1,y.1,z.1} : Finset R)
  have hw : W ⊆ U := by
    intro u hu
    simp only [W,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact hr
    · exact ht _ hx
    · exact ht _ hy
    exact ht _ hz
  have hw' : W.card ≤ 4 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  obtain ⟨P,hp⟩ := hl _ hw hw'
  exact three_faces hp (by simp [W]) hT hx hy hz (by simp [W]) (by simp [W])
    (by simp [W]) hi ii hj jj xz kk

def covers (A : Matrix R m) (H : Finset (Fin m)) (T S : Finset (Ticket R)) : Prop :=
  ∀ i ∈ H, ∀ j ∈ H,
    (∀ z ∈ T, ∃ x ∈ S, bit A x i = bit A z i ∧ bit A x j = bit A z j) ∨
    ∃ x ∈ S, ∃ y ∈ S, bit A x i ≠ bit A y i ∧ bit A x j ≠ bit A y j

theorem sampling (hl : localFit rooted A U 4) (hr : r ∈ U)
    (ht : ∀ x ∈ T, x.1 ∈ U) (hT : projects A (heterozygous A r) T) :
    ∃ S ⊆ T, S.card ≤ 2 ∧ covers A (heterozygous A r) T S := by
  by_cases hn : T.Nonempty
  · obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image (T ×ˢ T)
      (fun p => (diff A (heterozygous A r) p.1 p.2).card) (hn.product hn)
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have span := fun {z} (hz : z ∈ T) {k} (hk : k ∈ heterozygous A r) =>
      diameter hl hr ht hT hx hy (fun a ha b hb => hmax (a,b) (mem_product.mpr ⟨ha,hb⟩)) hz hk
    refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),
      (card_insert_le _ _).trans (by simp),fun i hi j hj => ?_⟩
    by_cases ii : bit A x i = bit A y i
    · left
      intro z hz
      by_cases jj : bit A x j = bit A z j
      · exact ⟨x,by simp,span hz hi ii,jj⟩
      exact ⟨y,by simp,ii.symm.trans (span hz hi ii),bool_unique
        (mt Eq.symm (mt (span hz hj) jj)) (Ne.symm jj)⟩
    by_cases jj : bit A x j = bit A y j
    · left
      intro z hz
      by_cases he : bit A x i = bit A z i
      · exact ⟨x,by simp,he,span hz hj jj⟩
      exact ⟨y,by simp,bool_unique (Ne.symm ii) (Ne.symm he),jj.symm.trans (span hz hj jj)⟩
    exact .inr ⟨x,by simp,y,by simp,ii,jj⟩
  · exact ⟨∅,empty_subset _,by simp,fun i _ j _ => .inl (by simp [not_nonempty_iff_eq_empty.mp hn])⟩

end PhaseObstructions
