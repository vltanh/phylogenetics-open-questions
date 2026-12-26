module
public import BackboneDegree.Trees
@[expose] public noncomputable section
namespace BackboneDegree
open Finset Shape
open scoped Classical
variable {α : Type} [DecidableEq α] {s u v : Finset α} {x y : α}
  {key : α → ℕ} {P : Finset α → Prop} {t l b : Shape α}


abbrev Choices (key : α → ℕ) (s : Finset α) (P : Finset α → Prop) (x : α) :=
  (u : ↥(halves s x)) × Trees key u.val P × Trees key (s \ u.val) P

def arrange (key : α → ℕ) (l b : Shape α) :=
  if leads key (taxa l) (taxa b) then Shape.fork l b else .fork b l

def combine (p : Choices key s P x) : Shape α := arrange key p.2.1.val p.2.2.val

theorem arrange_ok (hk : Set.InjOn key (↑s : Set α)) (hp : P s) (p : Choices key s P x) :
    treeOK key s P (combine p) := by
  obtain ⟨u,⟨l,hl⟩,⟨b,hb⟩⟩ := p
  have hs := (ssubset_def.mp (half_iff.mp u.2).1).1
  have he : u.val ∪ (s \ u.val) = s := union_sdiff_of_subset hs
  have hd : Disjoint u.val (s \ u.val) := disjoint_left.mpr fun _ h h1 => (mem_sdiff.mp h1).2 h
  have ul := taxa_ne l
  have vb := taxa_ne b
  rw [hl.leaves] at ul
  rw [hb.leaves] at vb
  change treeOK key s P (arrange key l b)
  unfold arrange
  rw [hl.leaves,hb.leaves]
  split
  · next ho => exact hl.join hb hd he ho hp
  next ho =>
    exact hb.join hl hd.symm ((union_comm _ _).trans he)
      ((order_cases hk ul vb hd he).resolve_left ho) hp

theorem arrange_inj {l' b' : Shape α} (hx : x ∈ taxa l) (hn : x ∉ taxa b')
    (h : arrange key l b = arrange key l' b') : l = l' ∧ b = b' := by
  unfold arrange at h
  split at h <;> split at h <;> simp only [Shape.fork.injEq] at h <;> grind

theorem combine_inj : Function.Injective (combine (x := x) (s := s) (P := P) (key := key)) := by
  rintro ⟨⟨u,hu⟩,⟨l,hl⟩,⟨b,hb⟩⟩ ⟨⟨v,hv⟩,⟨l',hl'⟩,⟨b',hb'⟩⟩ h
  change treeOK key u P l at hl
  change treeOK key v P l' at hl'
  change treeOK key (s \ v) P b' at hb'
  have hx : x ∈ taxa l := hl.leaves.symm ▸ (half_iff.mp hu).2
  have hn : x ∉ taxa b' := by rw [hb'.leaves]; simp [(half_iff.mp hv).2]
  obtain ⟨rfl,rfl⟩ := arrange_inj (key := key) hx hn (l' := l') (b := b) h
  have e := hl.leaves.symm.trans hl'.leaves
  subst v
  rfl

theorem choose_parts (hl : treeOK key (taxa l) P l) (hb : treeOK key (taxa b) P b)
    (hd : Disjoint (taxa l) (taxa b)) (he : taxa l ∪ taxa b = s)
    (hx : x ∈ taxa l) : ∃ p : Choices key s P x, combine p = arrange key l b := by
  have h := smaller_left (taxa_ne b) hd.symm ((union_comm _ _).trans he)
  have q : s \ taxa l = taxa b := by rw [← he,union_sdiff_cancel_left hd]
  have hh : treeOK key (s \ taxa l) P b := by rw [q]; exact hb
  exact ⟨⟨⟨taxa l,half_iff.mpr ⟨h,hx⟩⟩,⟨l,hl⟩,⟨b,hh⟩⟩,rfl⟩

theorem fork_equiv (hx : x ∈ s) (hn : 1 < s.card)
    (hk : Set.InjOn key (↑s : Set α)) (hp : P s) :
    Nonempty (Choices key s P x ≃ Trees key s P) := by
  refine ⟨Equiv.ofBijective (fun p => ⟨combine p,arrange_ok hk hp p⟩)
    ⟨fun _ _ h => combine_inj (congrArg Subtype.val h),?_⟩⟩
  rintro ⟨t,ht⟩
  cases t with
  | tip a => rw [← ht.leaves,taxa_tip,card_singleton] at hn; omega
  | fork l b =>
    obtain ⟨hl,hb,hd,he,ho,_⟩ := tree_fork.mp ht
    rw [← he] at hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨p,hp⟩ := choose_parts hl hb hd he h
      exact ⟨p,Subtype.ext (hp.trans (by simp [arrange,ho]))⟩
    obtain ⟨p,hp⟩ := choose_parts hb hl hd.symm ((union_comm _ _).trans he) h
    exact ⟨p,Subtype.ext (hp.trans (by simp [arrange,ho.asymm]))⟩

end BackboneDegree
