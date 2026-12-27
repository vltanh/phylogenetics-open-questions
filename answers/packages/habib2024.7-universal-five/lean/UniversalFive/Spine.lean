module
public import UniversalFive.Balance
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T : Profile n} {X Y A : Finset (Fin n)} {f : Fin n → Fin n}
    {r i x : Fin n}

theorem slice_mem : x ∈ Slice X f i ↔ x ∈ X ∧ f x = i := mem_filter

theorem slices : ∑ i ∈ X.image f, (Slice X f i).card = X.card :=
  (card_eq_sum_card_fiberwise (f := f) (fun _ e => mem_image_of_mem f e)).symm

theorem slice_sub (h : Y ⊆ X) (f : Fin n → Fin n) (i : Fin n) :
    Slice Y f i ⊆ Slice X f i := filter_subset_filter _ h

theorem slice_in (h : i ∈ X.image f) : (Slice X f i).Nonempty := by
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact ⟨_,slice_mem.mpr ⟨hy,e⟩⟩

theorem slice_out (h : i ∉ X.image f) : Slice X f i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  exact h (mem_image.mpr ⟨a,slice_mem.mp ha⟩)

theorem Apart.sub {Y : Finset (Fin n)} (h : Apart f X) (s : Y ⊆ X) : Apart f Y :=
  fun _ _ i j => h (s i) (s j)

theorem Apart.one (h : Apart f X) (i : Fin n) : (Slice X f i).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨u,e⟩ := slice_mem.mp ha
  obtain ⟨v,r⟩ := slice_mem.mp hb
  exact h u v (e.trans r.symm)

def Pointed (T : Profile n) (X A : Finset (Fin n)) :=
  A.Nonempty → ∃ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, ∀ w ∉ X, ¬T a b w z

def Chain (T : Profile n) (X : Finset (Fin n)) (f : Fin n → Fin n) :=
  ∀ A ⊆ X, Apart f A → PathSet T A ∧ Pointed T X A

theorem chain_small (h : binary T) (A : Finset (Fin n)) (ha : A.card ≤ 1)
    (X : Finset (Fin n)) : PathSet T A ∧ Pointed T X A := by
  refine ⟨Or.inl ha,?_⟩
  rintro ⟨z,hz⟩
  refine ⟨z,hz,?_⟩
  intro a i b j _ _ q
  exact (h.dist q).1 (card_le_one.mp ha a i b j)

theorem extend_chain (h : binary T) (u : Cluster T Y) (ys : Y ⊆ X)
    (small : (A \ Y).card ≤ 1)
    (ih : PathSet T (A ∩ Y) ∧ Pointed T Y (A ∩ Y)) :
    PathSet T A ∧ Pointed T X A := by
  by_cases sub : A ⊆ Y
  · rw [inter_eq_left.mpr sub] at ih
    refine ⟨ih.1,?_⟩
    intro ne
    obtain ⟨z,hz,p⟩ := ih.2 ne
    exact ⟨z,hz,fun a i b j w hw => p a i b j w (mt (@ys w) hw)⟩
  by_cases ne : (A ∩ Y).Nonempty
  · obtain ⟨x,hx,hxy⟩ := not_subset.mp sub
    obtain ⟨z,hz,p⟩ := ih.2 ne
    obtain ⟨za,zy⟩ := mem_inter.mp hz
    have elim (a) (i : a ∈ A) (e : a ≠ x) : a ∈ Y := by
      by_contra ay
      exact e (card_le_one.mp small _ (mem_sdiff.mpr ⟨i,ay⟩) _ (mem_sdiff.mpr ⟨hx,hxy⟩))
    constructor
    · refine Or.inr ⟨x,hx,z,za,by grind,?_⟩
      intro a i b j q
      obtain ⟨_,e,_,r,_,_⟩ := h.dist q
      exact p a (mem_inter.mpr ⟨i,elim a i e⟩) b (mem_inter.mpr ⟨j,elim b j r⟩) x hxy q
    · refine fun _ => ⟨z,za,?_⟩
      intro a i b j w hw q
      have wy := mt (@ys w) hw
      obtain ⟨ab,aw,az,bw,bz,_⟩ := h.dist q
      by_cases ax : a = x
      · subst a
        exact h.thin (h.right (h.left q)) (u (elim b j ab.symm) zy hxy wy bz aw)
      by_cases bx : b = x
      · subst b
        exact h.thin (h.right q) (u (elim a i ax) zy hxy wy az bw)
      exact p a (mem_inter.mpr ⟨i,elim a i ax⟩) b (mem_inter.mpr ⟨j,elim b j bx⟩) w wy q
  · have e : A ⊆ A \ Y := by
      intro a ha
      exact mem_sdiff.mpr ⟨ha, fun j => ne ⟨a,mem_inter.mpr ⟨ha,j⟩⟩⟩
    exact chain_small h _ ((card_le_card e).trans small) X

structure Spine (T : Profile n) (r : Fin n) (X : Finset (Fin n))
    (f : Fin n → Fin n) : Prop where
  inside : ∀ a ∈ X, f a ∈ X
  chain : Chain T X f
  clade : ∀ i ∈ X.image f, Clade T r (Slice X f i)
  half : ∀ i ∈ X.image f, 2*(Slice X f i).card ≤ X.card ∨ X.card ≤ 1

theorem make_spine (h : binary T) (hx : Clade T r X) : ∃ f, Spine T r X f := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases small : X.card ≤ 1
    · refine ⟨id,fun _ e => e,fun A s _ => chain_small h A ((card_le_card s).trans small) X,
        ?_,fun _ _ => Or.inr small⟩
      intro i hi
      refine ⟨fun e => hx.1 (slice_mem.mp e).1,?_⟩
      intro a b c ha hb _ ne
      exact (ne ((slice_mem.mp ha).2.trans (slice_mem.mp hb).2.symm)).elim
    have ex : ∃ B Y, Clade T r B ∧ Clade T r Y ∧ B.Nonempty ∧ Y.Nonempty ∧
        Disjoint B Y ∧ X = B ∪ Y ∧ B.card ≤ Y.card := by
      obtain ⟨B,Y,u,v,p,q,d,e⟩ := divide h hx (by omega)
      rcases le_total B.card Y.card with s|s
      · exact ⟨B,Y,u,v,p,q,d,e,s⟩
      · exact ⟨Y,B,v,u,q,p,d.symm,e.trans (union_comm _ _),s⟩
    obtain ⟨B,Y,u,v,⟨b,hb⟩,q,d,e,le⟩ := ex
    have bs : B ⊆ X := e ▸ subset_union_left
    have ys : Y ⊆ X := e ▸ subset_union_right
    have sz : X.card = B.card + Y.card := by rw [e,card_union_of_disjoint d]
    have by' := disjoint_left.mp d hb
    obtain ⟨g,hg⟩ := ih Y (ssubset_iff_of_subset ys |>.mpr ⟨b,bs hb,by'⟩) v
    let f (x : Fin n) := if x ∈ Y then g x else b
    have out (i) (hi : i ∈ X) (n : i ∉ Y) : i ∈ B := by
      rw [e,mem_union] at hi
      exact hi.resolve_right n
    have bval : Slice X f b = B := by
      ext x
      rw [slice_mem]
      constructor
      · rintro ⟨i,eq⟩
        by_cases j : x ∈ Y
        · have w := hg.inside x j
          rw [show g x = b by simpa [f,j] using eq] at w
          contradiction
        exact out x i j
      exact fun j => ⟨bs j,by simp [f,disjoint_left.mp d j]⟩
    have rest (i : Fin n) (ne : i ≠ b) : Slice X f i = Slice Y g i := by
      ext x
      rw [slice_mem,slice_mem]
      by_cases j : x ∈ Y
      · simp [f,j,ys j]
      simp [f,j,Ne.symm ne]
    have rem (i : Fin n) (hi : i ∈ X.image f) (ne : i ≠ b) : i ∈ Y.image g := by
      by_contra bad
      have z := slice_in hi
      rw [rest i ne,slice_out bad] at z
      simp at z
    refine ⟨f,?_,?_,?_,?_⟩
    · intro x _
      unfold f
      split
      · exact ys (hg.inside _ (by assumption))
      exact bs hb
    · intro A ax af
      apply extend_chain h (v.cluster h) ys
      · apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨i₁,i₂⟩ := mem_sdiff.mp hi
        obtain ⟨j₁,j₂⟩ := mem_sdiff.mp hj
        exact af i₁ j₁ (by simp [f,i₂,j₂])
      apply hg.chain _ inter_subset_right
      intro i j hi hj eq
      obtain ⟨i₁,i₂⟩ := mem_inter.mp hi
      obtain ⟨j₁,j₂⟩ := mem_inter.mp hj
      exact af i₁ j₁ (by simpa [f,i₂,j₂] using eq)
    · intro i hi
      by_cases w : i = b
      · rwa [w,bval]
      rw [rest i w]
      exact hg.clade i (rem i hi w)
    · intro i hi
      left
      by_cases w : i = b
      · rw [w,bval]; omega
      rw [rest i w]
      have sub : Slice Y g i ⊆ Y := filter_subset _ _
      have sc := card_le_card sub
      have p := card_pos.mpr (show B.Nonempty from ⟨b,hb⟩)
      have r := hg.half i (rem i hi w)
      omega

end UniversalFive
