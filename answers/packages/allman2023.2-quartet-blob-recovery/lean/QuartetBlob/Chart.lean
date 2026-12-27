module

public import QuartetBlob.Compression

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {cap a b c fuel : ℕ} {P L R : Entry} {C : Chart}

lemma pool_iff : P ∈ pool cap a b C ↔
    (Border a b ∧ P = single a b) ∨
    (Legal cap a b ∧ ∃ c, a < c ∧ c < b ∧ ∃ L ∈ C a c, ∃ R ∈ C c b, P = merge a b L R) := by
  classical
  have one : ∀ (h : Prop) (F : Finset Entry), P ∈ (if h then F else ∅) ↔ h ∧ P ∈ F := by
    intro h F
    split <;> simp_all
  unfold pool
  rw [mem_union,one,one,mem_singleton]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [mem_biUnion]
  constructor
  · rintro ⟨m,hm,h⟩
    obtain ⟨lt,am⟩ := mem_filter.mp hm
    obtain ⟨⟨l,r⟩,hlr,eq⟩ := mem_image.mp h
    obtain ⟨hl,hr⟩ := mem_product.mp hlr
    exact ⟨m,am,mem_range.mp lt,l,hl,r,hr,eq.symm⟩
  rintro ⟨m,u,v,l,hl,r,hr,eq⟩
  exact ⟨m,mem_filter.mpr ⟨mem_range.mpr v,u⟩,mem_image.mpr ⟨(l,r),mem_product.mpr ⟨hl,hr⟩,
    eq.symm⟩⟩

variable [NeZero n] {T : Support n}

lemma chart_inside (h : P ∈ chart cap T fuel a b) : Accept cap a b T P := by
  induction fuel generalizing a b P with
  | zero => simp [chart] at h
  | succ f ih =>
    rw [chart] at h
    obtain ⟨hg,hs⟩ := mem_filter.mp (kept_subset h)
    refine ⟨?_,hs⟩
    rcases pool_iff.mp hg with ⟨j,rfl⟩|⟨ok,c,_,_,l,hl,r,hr,rfl⟩
    · exact Region.border j
    exact Region.join (ih hl).1 (ih hr).1 ok

lemma chart_merge (left : L ∈ chart cap T fuel a c) (right : R ∈ chart cap T fuel c b)
    (ok : Legal cap a b) (edge : imageSet n {(a,b)} ⊆ T) :
    ∃ W ∈ chart cap T (fuel+1) a b, Replaces n a b W (merge a b L R) := by
  obtain ⟨p,s⟩ := chart_inside left
  obtain ⟨q,t⟩ := chart_inside right
  have ac := (segment_bounds p).1
  have cb := (segment_bounds q).1
  rw [chart]
  apply kept_rep
  refine mem_filter.mpr ⟨pool_iff.mpr (Or.inr ⟨ok,c,ac,cb,L,left,R,right,rfl⟩),?_⟩
  rw [union_image]
  exact union_subset (union_subset edge s) t

theorem chart_dominates (bn : b < 2*n) (len : b ≤ a + fuel)
    (h : Accept cap a b T P) :
    ∃ Q ∈ chart cap T fuel a b, Replaces n a b Q P := by
  induction fuel generalizing a b P with
  | zero =>
    have := (segment_bounds h.1).1
    omega
  | succ f ih =>
    rcases P with ⟨Z,m⟩
    rcases h with ⟨r,hsub⟩
    change Region cap a b Z m at r
    cases r with
    | border j =>
      rw [chart]
      exact kept_rep _ _ _ (mem_filter.mpr ⟨pool_iff.mpr (Or.inl ⟨j,rfl⟩),hsub⟩)
    | @join _ _ c L R j k l r ok =>
      have ac := (segment_bounds l).1
      have cb := (segment_bounds r).1
      change imageSet n (merge a b (L,j) (R,k)).1 ⊆ T at hsub
      rw [union_image,union_subset_iff,union_subset_iff] at hsub
      obtain ⟨x,hx,rx⟩ := ih (P:=(L,j)) (cb.trans bn) (show c ≤ a+f by omega)
        ⟨l,hsub.1.2⟩
      obtain ⟨y,hy,ry⟩ := ih (P:=(R,k)) bn (show b ≤ c+f by omega) ⟨r,hsub.2⟩
      obtain ⟨z,hz,rz⟩ := chart_merge hx hy ok hsub.1.1
      exact ⟨z,hz,replaces_trans (R := merge a b (L,j) (R,k)) rz (replaces_join (L:=(L,j))
        (R:=(R,k)) (L':=x) (R':=y) bn l r (chart_inside hx).1
        (chart_inside hy).1 rx ry)⟩

omit [NeZero n] in
lemma cap_iff (hn : 4 ≤ n) : cap ∈ ({2*n-2,2*n-1} : Finset ℕ) ↔ FullRange n cap := by
  simp only [FullRange,mem_insert,mem_singleton]
  omega

lemma finalist_sound (hn : 4 ≤ n) (h : P ∈ finalists T) :
    Polygon n P.1 P.2 ∧ imageSet n P.1 = T := by
  obtain ⟨m,eq⟩ := mem_filter.mp h
  obtain ⟨cap,hcap,hp⟩ := mem_biUnion.mp m
  obtain ⟨u,v⟩ := chart_inside hp
  exact ⟨⟨cap,(cap_iff hn).mp hcap,u⟩,eq_of_subset_of_card_le v eq.ge⟩

lemma finalist_complete (hn : 4 ≤ n) (p : Polygon n P.1 P.2) (t : imageSet n P.1 = T) :
    ∃ Q ∈ finalists T, Q.2 ≤ P.2 := by
  obtain ⟨cap,hcap,hp⟩ := p
  have cn : cap < 2*n := by unfold FullRange at hcap; omega
  obtain ⟨q,hq,_,le,s⟩ := chart_dominates (P:=P) cn (Nat.zero_add cap).ge
    (show Accept cap 0 cap T P from ⟨hp,t.le⟩)
  have eq : (imageSet n q.1).card = (imageSet n P.1).card := le.antisymm' (by
    rw [t]
    exact card_le_card (chart_inside hq).2)
  exact ⟨q,mem_filter.mpr ⟨mem_biUnion.mpr ⟨cap,(cap_iff hn).mpr hcap,hq⟩,eq.trans (by rw [t])⟩,
    s eq⟩

end QuartetBlobProof
