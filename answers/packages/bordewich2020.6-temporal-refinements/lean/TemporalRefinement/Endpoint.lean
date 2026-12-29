module

public import TemporalRefinement.Strips
public import TemporalRefinement.Locality

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}


theorem near_mem : x ∈ nearEnds S f k ↔ ∃ A ∈ S, x ∈ A ∧
    ((lower f A x).card ≤ k+1 ∨ (upper f A x).card ≤ k+1) := by
  simp only [nearEnds,mem_biUnion,mem_filter]

theorem near_count (S : Row) (f : ℕ → ℕ) (k : ℕ) : (nearEnds S f k).card ≤ S.card * (2*(k+1)) := by
  apply card_biUnion_le_card_mul
  intro A _
  let L := A.filter fun i => (lower f A i).card ≤ k+1
  let U := A.filter fun i => (upper f A i).card ≤ k+1
  have hl : L.card ≤ k+1 := by
    rcases L.eq_empty_or_nonempty with he | he
    · simp [he]
    obtain ⟨z,hz,hmax⟩ := exists_max_image L f he
    refine (card_le_card ?_).trans (mem_filter.mp hz).2
    exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,hmax i hi⟩
  have hu : U.card ≤ k+1 := by
    rcases U.eq_empty_or_nonempty with he | he
    · simp [he]
    obtain ⟨z,hz,hmin⟩ := exists_min_image U f he
    refine (card_le_card ?_).trans (mem_filter.mp hz).2
    exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,hmin i hi⟩
  apply (card_le_card ?_).trans ((card_union_le L U).trans (by omega))
  intro y hy
  obtain ⟨hy',hr⟩ := mem_filter.mp hy
  exact mem_union.mpr (hr.imp (fun he => mem_filter.mpr ⟨hy',he⟩)
    (fun he => mem_filter.mpr ⟨hy',he⟩))

theorem near_mono (hj : j < k) (hy : y ∈ nearEnds (S.image fun B => B.erase x) f j) :
    y ∈ nearEnds S f k := by
  obtain ⟨B,hb,hy,h⟩ := near_mem.mp hy
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
  refine near_mem.mpr ⟨A,ha,(mem_erase.mp hy).2,?_⟩
  have aux (p : ℕ → Prop) [DecidablePred p] (hh : ((A.erase x).filter p).card ≤ j+1) :
      (A.filter p).card ≤ k+1 := by
    have hsub : A.filter p ⊆ insert x ((A.erase x).filter p) := by
      intro i hi
      by_cases he : i = x
      · exact mem_insert.mpr (Or.inl he)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr
        ⟨he,(mem_filter.mp hi).1⟩,(mem_filter.mp hi).2⟩)
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  exact h.imp (aux (fun i => f i ≤ f y)) (aux (fun i => f y ≤ f i))

theorem Chart.outside_small (h : Chart P S f) (hx : x ∉ nearEnds S f k)
    (hk : 1 ≤ k) (hlive : x ∈ P.taxa) : x ∉ small P 1 := by
  intro hs
  obtain ⟨t,ht,C,hC,hc,hxC⟩ := mem_small.mp hs
  obtain ⟨A,ha,hxa⟩ := h.cover x hlive
  have hsub : upper f A x ⊆ C := by
    intro i hi
    obtain ⟨hi,hle⟩ := mem_filter.mp hi
    exact h.order _ ha _ hxa _ hi hle t ht C hC hxC
  exact hx (near_mem.mpr ⟨_,ha,hxa,Or.inr ((card_le_card hsub).trans (by omega))⟩)

def Bracket (A : Finset ℕ) (f : ℕ → ℕ) (a x b : ℕ) : Prop :=
  a ∈ A ∧ b ∈ A ∧ f a < f x ∧ f x < f b ∧
    ∀ z ∈ A, z ≠ x → f z ≤ f a ∨ f b ≤ f z

theorem Chart.adjacent (h : Chart P S f) (hr : Reduced P) (ha : A ∈ S)
    (hx : x ∉ nearEnds S f k) (hxa : x ∈ A) :
    ∃ a b, Bracket A f a x b := by
  have hl : 1 < (lower f A x).card := by
    by_contra! hn
    exact hx (near_mem.mpr ⟨_,ha,hxa,Or.inl (by omega)⟩)
  have hu : 1 < (upper f A x).card := by
    by_contra! hn
    exact hx (near_mem.mpr ⟨_,ha,hxa,Or.inr (by omega)⟩)
  have hlow : ((lower f A x).erase x).Nonempty := card_pos.mp (by
    unfold lower at hl ⊢
    rw [card_erase_of_mem (mem_filter.mpr ⟨hxa,le_refl _⟩ : x ∈ lower f A x)];omega)
  have hupp : ((upper f A x).erase x).Nonempty := card_pos.mp (by
    unfold upper at hu ⊢
    rw [card_erase_of_mem (mem_filter.mpr ⟨hxa,le_refl _⟩ : x ∈ upper f A x)];omega)
  obtain ⟨a,ha',hmax⟩ := exists_max_image _ f hlow
  obtain ⟨b,hb',hmin⟩ := exists_min_image _ f hupp
  obtain ⟨hax,ha'⟩ := mem_erase.mp ha'
  obtain ⟨hbx,hb'⟩ := mem_erase.mp hb'
  obtain ⟨haa,ha'⟩ := mem_filter.mp ha'
  obtain ⟨hba,hb'⟩ := mem_filter.mp hb'
  refine ⟨a,b,haa,hba,lt_of_le_of_ne ha' (fun he => hax (h.unique hr ha haa hxa he)),
    lt_of_le_of_ne hb' (fun he => hbx (h.unique hr ha hba hxa he.symm)),?_⟩
  intro z hz hne
  rcases le_total (f z) (f x) with he | he
  · exact Or.inl (hmax _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hz,he⟩⟩))
  exact Or.inr (hmin _ (mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hz,he⟩⟩))

theorem Chart.row_alternative (h : Chart P S f) (ha : A ∈ S) (hxa : x ∈ A)
    (hbr : Bracket A f a x b) (ht : t ∈ P.rows) (hne : z ≠ x) (hz : sib t x z) :
    sib t x a ∨ sib t x b := by
  obtain ⟨haa,hba,hax,hxb,hadj⟩ := hbr
  by_contra! hn
  have h1 := h.order A ha a haa x hxa hax.le t ht
  have h2 := h.order A ha x hxa b hba hxb.le t ht
  have hex : ∃ C ∈ t, x ∈ C ∧ a ∉ C := by
    by_contra! h
    exact hn.1 fun C hc => ⟨h C hc,h1 _ hc⟩
  have hex' : ∃ D ∈ t, b ∈ D ∧ x ∉ D := by
    by_contra! h
    exact hn.2 fun C hc => ⟨h2 C hc,h C hc⟩
  obtain ⟨C,hc,hxc,hac⟩ := hex
  obtain ⟨D,hd,hbd,hxd⟩ := hex'
  have hzc := (hz C hc).mp hxc
  have hzd : z ∉ D := fun h => hxd ((hz D hd).mpr h)
  have hza := (h.interval t ht C hc D hd A ha a haa b hba (hax.le.trans hxb.le)
    hac (h2 _ hc hxc) hbd z hzc hzd).1
  rcases hadj _ hza hne with he | he
  · exact hac (h.order _ ha _ hza _ haa he t ht C hc hzc)
  exact hzd (h.order _ ha _ hba _ hza he t ht D hd hbd)

theorem Chart.near_disjoint (h : Chart P S f) (ha : A ∈ S) (hxa : x ∈ A)
    (hbr : Bracket A f a x b) (hj : j < k)
    (hx : x ∉ nearEnds S f k) (hy : y ∈ nearEnds (S.image fun B => B.erase x) f j) :
    y ∉ ({a,b} : Finset ℕ) := by
  intro hy'
  obtain ⟨haa,hba,hax,hxb,hbr⟩ := hbr
  have hya : y ∈ A := (mem_insert.mp hy').elim (fun he => he.symm ▸ haa)
    (fun he => (mem_singleton.mp he).symm ▸ hba)
  obtain ⟨B,hb,hy,hend⟩ := near_mem.mp hy
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
  have heq := h.apart _ ha _ hc _ hya (mem_erase.mp hy).2
  subst C
  have bounds : f a ≤ f y ∧ f y ≤ f b := by
    rcases mem_insert.mp hy' with he | he
    · rw [he]
      exact ⟨le_refl _,hax.le.trans hxb.le⟩
    rw [mem_singleton.mp he]
    exact ⟨hax.le.trans hxb.le,le_refl _⟩
  apply hx
  refine near_mem.mpr ⟨_,ha,hxa,?_⟩
  rcases hend with hl | hu
  · left
    have hsub : lower f A x ⊆ insert x (lower f (A.erase x) y) := by
      intro z hz
      obtain ⟨hz,hzx⟩ := mem_filter.mp hz
      by_cases he : z = x
      · exact mem_insert.mpr (Or.inl he)
      have := hbr z hz he
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hz⟩,by omega⟩)
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  right
  have hsub : upper f A x ⊆ insert x (upper f (A.erase x) y) := by
    intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    by_cases he : z = x
    · exact mem_insert.mpr (Or.inl he)
    have := hbr z hz he
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hz⟩,by omega⟩)
  have := (card_le_card hsub).trans (card_insert_le _ _)
  omega


theorem Chart.bracket_move (h : Chart P S f) (ha : A ∈ S) (hxa : x ∈ A)
    (hbr : Bracket A f a x b) (hm : Move m P x D) : Move m P x {a,b} := by
  have ha' := h.inside _ ha hbr.1
  have hb' := h.inside _ ha hbr.2.1
  have hl := hbr.2.2.1
  have hu := hbr.2.2.2.1
  have hne : a ≠ b := fun he => by rw [he] at hl;omega
  refine ⟨hm.live,insert_subset (mem_erase.mpr ⟨fun e => by rw [e] at hl;omega,ha'⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨fun e => by rw [e] at hu;omega,hb'⟩)),
    insert_nonempty _ _,fun _ => (card_eq_two.mpr ⟨_,_,hne,rfl⟩).le,?_⟩
  intro t ht
  obtain ⟨z,hz,hs⟩ := hm.cover t ht
  rcases h.row_alternative ha hxa hbr ht (mem_erase.mp (hm.inside hz)).1 hs with hh | hh
  · exact ⟨a,mem_insert_self _ _,hh⟩
  exact ⟨b,mem_insert_of_mem (mem_singleton_self _),hh⟩

theorem first_at_end (hp : good P) (hr : Reduced P) (h : Chart P S f)
    (hs : Plays m P k) (hn : 2 ≤ P.taxa.card) :
    ∃ x ∈ nearEnds S f k, ∃ D, Move m P x D ∧
      ∃ j, Plays m (restrict P x) j ∧ j + (D.card - 1) ≤ k := by
  induction hs generalizing S with
  | done hh => omega
  | @pick P x j k D hm ht hb ih =>
    by_cases hx : x ∈ nearEnds S f k
    · exact ⟨x,hx,D,hm,j,ht,hb⟩
    have hd := hm.positive hr
    have hj : j < k := by omega
    have hx1 := h.outside_small hx (by omega) hm.live
    have hq := hm.good hp
    have hrq := reduced_after hp hr (le_refl _) hx1
    have hmany : 2 ≤ (restrict P x).taxa.card := by
      have hle := card_le_card hm.inside
      exact hd.trans hle
    obtain ⟨y,hy,E,hu,r,hv,hb'⟩ := ih hq hrq (h.restrict x) hmany
    obtain ⟨A,ha,hxa⟩ := h.cover x hm.live
    obtain ⟨a,b,hbr⟩ := h.adjacent hr ha hx hxa
    have hn := h.near_disjoint ha hxa hbr hj hx hy
    have halt := (h.bracket_move ha hxa hbr hm).after (mem_erase.mp hu.live).1.symm hn
    have hsz : ({a,b} : Finset ℕ).card ≤ 2 :=
      (card_insert_le a {b}).trans (by rw [card_singleton])
    rw [restrict_comm] at hv
    exact ⟨y,near_mono hj hy,E,hu.before hp (le_refl _) hx1,
      r+1,.pick halt hv (by omega),by omega⟩

end TemporalRefinement
