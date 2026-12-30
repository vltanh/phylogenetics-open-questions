module

public import MuFingerprint.TripDefs

@[expose] public section

namespace MuFingerprint

open Relation

private lemma path_increases {V : Type*} {F : Flow V} {x y : V}
    (p : ReflTransGen F.arc x y) : x = y ∨ F.rank x < F.rank y := by
  induction p with
  | refl => exact .inl rfl
  | tail _ e ih =>
    have lt := F.increase e
    rcases ih with rfl | h
    · exact .inr lt
    · exact .inr (h.trans lt)

private lemma self_through {V : Type*} (F : Flow V) (x : V) : Through F x x := by
  rintro ⟨nr,p⟩
  rcases p.cases_tail with eq | ⟨_,_,_,h⟩
  · exact nr eq.symm
  · exact h rfl

private lemma root_through {V : Type*} (F : Flow V) (x : V) : Through F F.root x :=
  fun h => h.1 rfl

theorem through_recurrence {V : Type*} (F : Flow V) (x y : V) (ny : y ≠ F.root) :
    Through F x y ↔ x = y ∨ ∀ w, F.arc w y → Through F x w := by
  constructor
  · intro h
    by_cases e : x = y
    · exact .inl e
    exact .inr fun w hw ⟨nr,p⟩ => h ⟨nr,p.tail ⟨hw,Ne.symm e⟩⟩
  · rintro (rfl|h)
    · exact self_through _ _
    rintro ⟨nr,p⟩
    obtain ⟨w,pw,e,_⟩ := p.cases_tail.resolve_left ny
    exact h w e ⟨nr,pw⟩

theorem through_reaches {V : Type*} (F : Flow V) (x y : V) (h : Through F x y) :
    ReflTransGen F.arc x y := by
  induction y using (measure F.rank).wf.induction with
  | h y ih =>
    by_cases e : y = F.root
    · subst y
      have hx : F.root = x := by_contra fun ne => h ⟨ne,.refl⟩
      exact hx ▸ ReflTransGen.refl
    obtain ⟨w,_,p⟩ := (F.rooted y).cases_tail.resolve_left e
    rcases (through_recurrence F x y e).mp h with rfl | k
    · exact .refl
    exact (ih w (F.increase p) (k w p)).tail p

private lemma through_before {V : Type*} {F : Flow V} {x y : V}
    (h : Through F x y) (ne : x ≠ y) : F.rank x < F.rank y :=
  (path_increases (through_reaches F x y h)).resolve_left ne

private lemma through_trans {V : Type*} {F : Flow V} {x y z : V}
    (h : Through F x y) (k : Through F y z) : Through F x z := by
  induction z using (measure F.rank).wf.induction with
  | h z ih =>
    by_cases yz : y = z
    · exact yz ▸ h
    have nz : z ≠ F.root := by
      intro e
      exact k ⟨by rwa [← e,ne_comm],by rw [e]⟩
    refine (through_recurrence F x z nz).mpr (.inr ?_)
    intro w hw
    exact ih _ (F.increase hw) (((through_recurrence F y z nz).mp k).resolve_left yz w hw)

theorem through_order {V : Type*} (F : Flow V) (x y z : V)
    (hx : Through F x z) (hy : Through F y z) (le : F.rank x ≤ F.rank y) :
    Through F x y := by
  induction z using (measure F.rank).wf.induction with
  | h z ih =>
    by_cases yz : y = z
    · exact yz.symm ▸ hx
    have lt := through_before hy yz
    have xz : x ≠ z := by intro e;rw [e] at le;omega
    have nz : z ≠ F.root := by
      intro e
      exact hy ⟨by rwa [← e,ne_comm],by rw [e]⟩
    obtain ⟨w,_,p⟩ := (F.rooted z).cases_tail.resolve_left nz
    exact ih w (F.increase p)
      (((through_recurrence F x z nz).mp hx).resolve_left xz w p)
      (((through_recurrence F y z nz).mp hy).resolve_left yz w p)

theorem parent_exists {V : Type*} [Fintype V] (F : Flow V) : ∃ d, DomParent F d := by
  classical
  have last (v) : ∃ y, (v = F.root → y = F.root) ∧ (v ≠ F.root →
      F.rank y < F.rank v ∧ ∀ u, (Through F u y ↔ ∀ w, F.arc w v → Through F u w)) := by
    by_cases hv : v = F.root
    · exact ⟨F.root, fun _ => rfl, fun h => (h hv).elim⟩
    let A := Finset.univ.filter fun u => Through F u v ∧ u ≠ v
    have nonempty : A.Nonempty := ⟨F.root,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,root_through _ _,Ne.symm hv⟩⟩
    obtain ⟨y,hy,maximal⟩ := A.exists_max_image F.rank nonempty
    obtain ⟨_,d,nv⟩ := Finset.mem_filter.mp hy
    refine ⟨y,fun h => (hv h).elim,fun _ => ⟨through_before d nv,?_⟩⟩
    intro u
    constructor
    · intro hu w hw
      exact through_trans hu (((through_recurrence F y v hv).mp d).resolve_left nv w hw)
    · intro h
      have uv := (through_recurrence F u v hv).mpr (.inr h)
      obtain ⟨w,_,pw⟩ := (F.rooted v).cases_tail.resolve_left hv
      have ne : u ≠ v := by
        have le := path_increases (through_reaches F u w (h w pw))
        have lt := F.increase pw
        intro e
        rcases le with eq | lt'
        · rw [← eq,e] at lt; omega
        · rw [e] at lt';omega
      exact through_order F u y v uv d
        (maximal u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,uv,ne⟩))
  choose d hd using last
  exact ⟨d,(hd F.root).1 rfl,fun v => (hd v).2⟩

theorem dominator_tree {V : Type*} (F : Flow V) (d : V → V) (hd : DomParent F d)
    (x y : V) :
    Through F x y ↔ ReflTransGen (DomLink F d) x y := by
  induction y using (measure F.rank).wf.induction with
  | h y ih =>
    by_cases e : y = F.root
    · subst y
      constructor
      · intro hx
        have he : F.root = x := by_contra fun h => hx ⟨h,.refl⟩
        rw [he]
      · intro p
        rcases p.cases_tail with h | ⟨_,_,ne,_⟩
        · rw [h];exact self_through _ _
        · exact (ne rfl).elim
    obtain ⟨lt,eq⟩ := hd.2 y e
    rw [through_recurrence F x y e,← eq x,ih (d y) lt]
    constructor
    · rintro (rfl|p)
      · exact .refl
      · exact p.tail ⟨e,rfl⟩
    · intro p
      rcases p.cases_tail with he | ⟨w,pw,_,h⟩
      · exact .inl he.symm
      · exact .inr (h.symm ▸ pw)

end MuFingerprint
