module

public import QuartetBlob.Window

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {a b c cap : ℕ} [NeZero n] {L R : Entry}

lemma union_image (a b : ℕ) (L R : Entry) :
    imageSet n (merge a b L R).1 =
    imageSet n {(a,b)} ∪ imageSet n L.1 ∪ imageSet n R.1 := by
  ext e
  simp only [mem_union,mem_imageSet,mem_imageAt,merge,mem_insert,mem_singleton]
  constructor
  · rintro ⟨w,⟨d,hd,o⟩,u⟩
    rcases hd with rfl|h|h
    · exact Or.inl (Or.inl ⟨w,⟨_,rfl,o⟩,u⟩)
    · exact Or.inl (Or.inr ⟨w,⟨_,h,o⟩,u⟩)
    exact Or.inr ⟨w,⟨_,h,o⟩,u⟩
  rintro ((⟨w,⟨d,hd,o⟩,u⟩|⟨w,⟨d,hd,o⟩,u⟩)|⟨w,⟨d,hd,o⟩,u⟩)
  · exact ⟨w,⟨_,Or.inl hd,o⟩,u⟩
  · exact ⟨w,⟨_,Or.inr (Or.inl hd),o⟩,u⟩
  exact ⟨w,⟨_,Or.inr (Or.inr hd),o⟩,u⟩

lemma join_overlap (bn : b < 2*n) (l : Region cap a c L.1 L.2)
    (r : Region cap c b R.1 R.2) :
    imageSet n {(a,b)} ∩ imageSet n L.1 = imageSet n {(a,b)} ∩ mask n a c L ∧
    (imageSet n {(a,b)} ∪ imageSet n L.1) ∩ imageSet n R.1 =
      (imageSet n {(a,b)} ∪ mask n a c L) ∩ mask n c b R := by
  have ac := (segment_bounds l).1
  have cb := (segment_bounds r).1
  have cn := cb.trans bn
  have eleft {e : Key n} (o : e ∈ imageSet n {(a,b)}) (p : e ∈ imageSet n L.1) :
      e ∈ mask n a c L := by
    refine mem_inter.mpr ⟨p,common l cn p (seen o _ ?_)⟩
    intro d hd
    obtain rfl := mem_singleton.mp hd
    dsimp
    omega
  have eright {e : Key n} (o : e ∈ imageSet n {(a,b)}) (p : e ∈ imageSet n R.1) :
      e ∈ mask n c b R := by
    refine mem_inter.mpr ⟨p,common r bn p (seen o _ ?_)⟩
    intro d hd
    obtain rfl := mem_singleton.mp hd
    dsimp
    omega
  have shared_pts {e : Key n} (p : e ∈ imageSet n L.1) (q : e ∈ imageSet n R.1) :
      e ∈ mask n a c L ∧ e ∈ mask n c b R := by
    refine ⟨mem_inter.mpr ⟨p,common l cn p (seen q _ ?_)⟩,
      mem_inter.mpr ⟨q,common r bn q (seen p _ ?_)⟩⟩
    · intro d hd
      obtain ⟨_,_,_,_⟩ := (segment_bounds r).2 _ hd
      omega
    intro d hd
    obtain ⟨_,_,_,_⟩ := (segment_bounds l).2 _ hd
    omega
  constructor
  · ext e
    simp only [mem_inter]
    exact ⟨fun ⟨o,p⟩ => ⟨o,eleft o p⟩,fun ⟨o,p⟩ => ⟨o,(mem_inter.mp p).1⟩⟩
  ext e
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨o|p,q⟩
    · exact ⟨Or.inl o,eright o q⟩
    exact ⟨Or.inr (shared_pts p q).1,(shared_pts p q).2⟩
  rintro ⟨h,q⟩
  exact ⟨h.imp_right (fun hp => (mem_inter.mp hp).1),(mem_inter.mp q).1⟩

theorem score_recurrence (bn : b < 2*n) (l : Region cap a c L.1 L.2)
    (r : Region cap c b R.1 R.2) :
    (imageSet n (merge a b L R).1).card + (mask n a c L).card + (mask n c b R).card =
    (imageSet n L.1).card + (imageSet n R.1).card + (shared n a c b L R).card := by
  rw [union_image]
  unfold shared
  obtain ⟨u,v⟩ := join_overlap bn l r
  have x := card_union_add_card_inter (imageSet n {(a,b)}) (imageSet n L.1)
  have y := card_union_add_card_inter (imageSet n {(a,b)} ∪ imageSet n L.1) (imageSet n R.1)
  rw [u] at x
  rw [v] at y
  have := card_union_add_card_inter (imageSet n {(a,b)}) (mask n a c L)
  have := card_union_add_card_inter (imageSet n {(a,b)} ∪ mask n a c L) (mask n c b R)
  omega

theorem mask_recurrence (bn : b < 2*n) (l : Region cap a c L.1 L.2)
    (r : Region cap c b R.1 R.2) :
    mask n a b (merge a b L R) = shared n a c b L R ∩ wall n a b := by
  have ac := (segment_bounds l).1
  have cb := (segment_bounds r).1
  have cn := cb.trans bn
  have an := ac.trans cn
  ext e
  unfold mask shared
  rw [union_image]
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨(h|h)|h,m⟩
    · exact ⟨Or.inl (Or.inl h),m⟩
    · refine ⟨Or.inl (Or.inr (mem_inter.mpr ⟨h,common l cn h ?_⟩)),m⟩
      intro x hx
      rcases (wall_iff.mp m).2 x hx with p|p
      · exact ⟨a,⟨an,Or.inl le_rfl⟩,p⟩
      exact ⟨b,⟨bn,Or.inr cb.le⟩,p⟩
    refine ⟨Or.inr (mem_inter.mpr ⟨h,common r bn h ?_⟩),m⟩
    intro x hx
    rcases (wall_iff.mp m).2 x hx with p|p
    · exact ⟨a,⟨an,Or.inl ac.le⟩,p⟩
    exact ⟨b,⟨bn,Or.inr le_rfl⟩,p⟩
  rintro ⟨(h|h)|h,m⟩
  · exact ⟨Or.inl (Or.inl h),m⟩
  · exact ⟨Or.inl (Or.inr (mem_inter.mp h).1),m⟩
  exact ⟨Or.inr (mem_inter.mp h).1,m⟩

end QuartetBlobProof
