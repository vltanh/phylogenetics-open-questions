module

public import SubnetworkRepair.GallDefs

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

lemma record_ext {L : Type*} {a b : GallRecord L}
    (h : ∀ i j, a.marker i j ↔ b.marker i j)
    (k : ∀ i j l, a.order i j l ↔ b.order i j l)
    (t : ∀ i j l, a.rooted i j l ↔ b.rooted i j l) : a = b := by
  have he : a.marker = b.marker := by ext i j; exact h i j
  have ke : a.order = b.order := by ext i j l; exact k i j l
  have te : a.rooted = b.rooted := by ext i j l; exact t i j l
  cases a
  cases b
  congr

theorem gall_projection {L : Type*} [DecidableEq L] (g : Gall L) (S T : Finset L)
    (sub : T ⊆ S) : (g.view S).project T = g.view T := by
  refine record_ext ?_ ?_ ?_
  · intro i j
    simp only [Gall.view,GallRecord.project]
    exact ⟨fun ⟨a,b,_,_,h⟩ => ⟨a,b,h⟩,fun ⟨a,b,h⟩ => ⟨a,b,sub a,sub b,h⟩⟩
  · intro i j k
    simp only [Gall.view,GallRecord.project]
    exact ⟨fun ⟨a,b,c,_,_,_,h⟩ => ⟨a,b,c,h⟩,fun ⟨a,b,c,h⟩ => ⟨a,b,c,sub a,sub b,sub c,h⟩⟩
  · intro i j k
    simp only [Gall.view,GallRecord.project]
    exact ⟨fun ⟨a,b,c,_,_,_,h⟩ => ⟨a,b,c,h⟩,fun ⟨a,b,c,h⟩ => ⟨a,b,c,sub a,sub b,sub c,h⟩⟩

lemma triple_at {L : Type*} [Nonempty (Triple L)] (h : L) : ∃ q : Triple L, q.h = h := by
  obtain ⟨q⟩ := ‹Nonempty (Triple L)›
  by_cases e : h = q.h
  · exact ⟨q,e.symm⟩
  by_cases f : h = q.x
  · exact ⟨⟨h,q.h,q.y,e,f ▸ q.xy,q.hy⟩,rfl⟩
  exact ⟨⟨h,q.h,q.x,e,f,q.hx⟩,rfl⟩

lemma marker_self {L : Type*} [DecidableEq L] (g : Gall L) (q : Triple L)
    (eq : q.h = g.hybrid) : (g.view q.labels).marker q.h q.x := by
  exact ⟨by simp [Triple.labels],by simp [Triple.labels],eq,q.hx.symm⟩

lemma order_transfer {L : Type*} [DecidableEq L] {allowed : L → Prop}
    {a b : Candidates L allowed} (eq : ∀ q, gallTrinet a q = gallTrinet b q)
    (x y : L) (h : a.val.before x y) : b.val.before x y := by
  obtain ⟨hx,hy,hxy⟩ := a.val.ordinary x y h
  let q : Required L allowed := ⟨⟨a.val.hybrid,x,y,hx.symm,hy.symm,hxy⟩,a.property⟩
  have ho : (gallTrinet a q).order a.val.hybrid x y :=
    ⟨by simp [q,Triple.labels],by simp [q,Triple.labels],by simp [q,Triple.labels],rfl,h⟩
  rw [eq q] at ho
  exact ho.2.2.2.2

theorem gall_encoding {L : Type*} [DecidableEq L] [Nonempty (Triple L)]
    (allowed : L → Prop) (a b : Candidates L allowed)
    (eq : ∀ q, gallTrinet a q = gallTrinet b q) : a = b := by
  obtain ⟨q,hq⟩ := triple_at a.val.hybrid
  have valid : allowed q.h := by rw [hq]; exact a.property
  have h : (gallTrinet a ⟨q,valid⟩).marker q.h q.x := marker_self a.val q hq
  rw [eq] at h
  have eh : a.val.hybrid = b.val.hybrid := hq.symm.trans h.2.2.1
  have eo : a.val.before = b.val.before := by
    ext x y
    exact ⟨order_transfer eq x y,order_transfer (fun t => (eq t).symm) x y⟩
  apply Subtype.ext
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      cases a
      cases b
      simp only at eh eo ⊢
      congr

def pairGall {L : Type*} [LinearOrder L] (q : Triple L) : Gall L where
  hybrid := q.h
  before := q.swapOrder
  ordinary := by
    intro a b
    have hx := q.hx
    have hy := q.hy
    have xy := q.xy
    simp only [Triple.swapOrder,Triple.other]
    grind
  transitive := by
    intro a b c
    have xy := q.xy
    simp only [Triple.swapOrder,Triple.other]
    grind
  arms := by
    refine ⟨fun a => decide (a = q.x ∨ a = q.y),?_⟩
    intro a b ha hb hne
    have xy := q.xy
    have h := lt_or_gt_of_ne hne
    simp only [Triple.swapOrder,Triple.other,decide_eq_decide]
    grind

lemma swap_rooted {L : Type*} [LinearOrder L] (q : Triple L) (x y z : L) :
    (pairGall q).code.rooted x y z ↔ (pairGall q.swapped).code.rooted x y z := by
  simp only [Gall.code,pairGall,Triple.swapOrder,Triple.other,Triple.swapped]
  grind

theorem gall_swap {L : Type*} [LinearOrder L] (q : Triple L) :
    ∃ a b : Gall L, a ≠ b ∧ a.hybrid = q.h ∧ b.hybrid = q.h ∧
      ∀ S : Finset L, a.view S ≠ b.view S ↔ q.labels ⊆ S := by
  have xy := q.xy
  have yes : (pairGall q).before q.x q.y := Or.inl ⟨rfl,rfl⟩
  have no : ¬(pairGall q.swapped).before q.x q.y := by
    simp [pairGall,Triple.swapOrder,Triple.swapped,Triple.other,xy]
  refine ⟨pairGall q,pairGall q.swapped,?_,rfl,rfl,fun S => ?_⟩
  · intro h
    rw [h] at yes
    exact no yes
  constructor
  · intro hd
    by_contra hn
    apply hd
    have hsub : ¬(q.h ∈ S ∧ q.x ∈ S ∧ q.y ∈ S) := by
      simpa only [Triple.labels,insert_subset_iff,singleton_subset_iff] using hn
    refine record_ext (fun _ _ => Iff.rfl) ?_ ?_
    · intro a b c
      simp only [Gall.view,GallRecord.project,Gall.code,pairGall,Triple.swapOrder,
        Triple.other,Triple.swapped]
      grind
    · intro x y z
      simp only [Gall.view,GallRecord.project,swap_rooted q]
  · intro h he
    have hsub : q.h ∈ S ∧ q.x ∈ S ∧ q.y ∈ S := by simpa only [Triple.labels,insert_subset_iff,singleton_subset_iff] using h
    have ho : ((pairGall q).view S).order q.h q.x q.y :=
      ⟨hsub.1,hsub.2.1,hsub.2.2,rfl,yes⟩
    rw [he] at ho
    exact no ho.2.2.2.2

end SubnetworkRepairProof
