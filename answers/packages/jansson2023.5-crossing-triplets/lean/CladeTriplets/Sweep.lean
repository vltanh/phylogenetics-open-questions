module
public import CladeTriplets.Intervals
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

variable {d x y l : Fin n}

theorem extend_link (i : intervals T) (f : Bool) (xy : x < y) (yc : y ≤ c) (cd : c < d) :
    linked T f x y d ↔ (y < c ∧ linked T f x y c) ∨ linked T f x c d := by
  cases f
  · have e : shows T y d x ↔ shows T y c x ∧ shows T c d x := by
      constructor
      · rintro ⟨U,j,a,b,m⟩
        have t := i U j _ _ _ a b yc cd.le
        exact ⟨⟨U,j,a,t,m⟩,U,j,t,b,m⟩
      rintro ⟨⟨U,j,a,b,m⟩,V,k,v,w,r⟩
      rcases T.chain j k b v with h|h
      · exact ⟨V,k,h a,w,r⟩
      exact ⟨U,j,a,h w,m⟩
    simp only [linked,Bool.false_eq_true,ite_false,e]
    rcases yc.eq_or_lt with rfl|g
    · have p : shows T y y x := ⟨{y},T.leaf_mem _,by simp,by simp,by simp [xy.ne]⟩
      simp [p]
    simp only [g,true_and]
    tauto
  simp only [linked,ite_true]
  constructor
  · rintro ⟨U,j,a,b,m⟩
    by_cases g : c ∈ U
    · exact .inr ⟨U,j,a,g,m⟩
    exact .inl ⟨yc.lt_of_ne (fun e => g (e ▸ b)),U,j,a,b,g⟩
  rintro (⟨_,U,j,a,b,m⟩|⟨U,j,a,b,m⟩)
  · exact ⟨U,j,a,b,fun h => m (i U j _ _ _ b h yc cd.le)⟩
  exact ⟨U,j,a,i U j _ _ _ a b xy.le yc,m⟩

theorem trans_link (f : Bool)
    (h : linked T f x y d) (k : linked T f y c d) : linked T f x c d := by
  cases f <;> simp only [linked,ite_true,Bool.false_eq_true,ite_false] at *
  · rintro ⟨U,u,b,j,m⟩
    by_cases t : y ∈ U
    · exact h ⟨U,u,t,j,m⟩
    exact k ⟨U,u,b,j,t⟩
  obtain ⟨U,u,a,b,m⟩ := h
  obtain ⟨V,v,t,w,r⟩ := k
  rcases T.chain u v b t with e|e
  · exact ⟨V,v,e a,w,r⟩
  exact ⟨U,u,a,e w,m⟩

theorem sweep_step {n : ℕ} (T : Tree n) (i : intervals T) (f : Bool) (c d l : Fin n)
    (adj : d.val = c.val + 1) (low : IsLeast (↑(leftEnd T f c d) : Set (Fin n)) l)
    (C : Clade n) (old : represents T f c C) :
    represents T f d (advance C c l) := by
  have cd : c < d := by omega
  obtain ⟨lc,e⟩ := endpoint T i f cd l low
  intro x y xy yd
  have yc : y ≤ c := by omega
  have xc := xy.trans_le yc
  rw [extend_link i f xy yc cd,e x xc.le]
  constructor
  · intro h
    by_cases m : l ≤ x
    · exact .inr m
    have t : ∀ z, x < z → z ≤ y → z ≤ l → z < c ∧ linked T f x z c := by
      intro z xz zy zl
      have zc : z < c := by
        by_contra! p
        exact h c (mem_filter.mpr ⟨mem_insert_self _ _,p.trans zl⟩) xc (p.trans zy)
      refine ⟨zc,(old x z xz zc).mp ?_⟩
      intro j a b w
      exact h j (mem_filter.mpr ⟨mem_insert_of_mem a,w.trans zl⟩) b (w.trans zy)
    rcases le_total y l with u|u
    · exact .inl (t y xy le_rfl u)
    have xl := lt_of_not_ge m
    obtain ⟨p,q⟩ := t l xl u le_rfl
    have w := (extend_link i f xl p.le cd).mpr (.inl ⟨p,q⟩)
    exact .inr ((e x xc.le).mp (trans_link f w ((e l lc).mpr le_rfl)))
  rintro (⟨yc',p⟩|m) j h b w
  · rcases mem_insert.mp (mem_filter.mp h).1 with rfl|a
    · exact yc'.not_ge w
    exact (old x y xy yc').mpr p j a b w
  exact b.not_ge ((mem_filter.mp h).2.trans m)

theorem overlay_iff (C D : Clade n) (x y : Fin n) :
    spanFree (C ∪ D) x y ↔ spanFree C x y ∧ spanFree D x y := by
  exact ⟨fun h => ⟨fun j t => h j (mem_union_left _ t),fun j t => h j (mem_union_right _ t)⟩,
    fun h j t => (mem_union.mp t).elim (h.1 j) (h.2 j)⟩

end CladeTriplets
