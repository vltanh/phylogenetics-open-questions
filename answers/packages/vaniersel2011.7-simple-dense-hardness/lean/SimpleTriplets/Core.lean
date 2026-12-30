module

public import SimpleTriplets.Degrees
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets.Network
open Finset Relation

variable {N : Network} {S A B X U : Taxa} {x y : ℕ}

private theorem smaller (L : N.legal X) (hn : 3 ≤ X.card) (side : N.internalSide X S)
    (minimal : ∀ T, N.internalSide X T → S.card ≤ T.card)
    (non : A.Nonempty) (sub : A ⊆ S) (lt : A.card < S.card) (ha : N.whole A) :
    2 ≤ (N.rim A).card ∧ ((N.rim A).card = 2 → N.root ∈ A) := by
  by_cases h : ∃ x ∈ A, x ≠ N.root
  · have high : 2 < (N.rim A).card := by
      by_contra low
      exact lt.not_ge (minimal A ⟨sub.trans side.1,Disjoint.mono_left sub side.2.1,h,
        ha,le_of_not_gt low⟩)
    omega
  · simp only [not_exists,not_and,not_not] at h
    obtain ⟨x,hx⟩ := non
    have root := h x hx
    have eq := eq_singleton_iff_unique_mem.mpr (show N.root ∈ A ∧ ∀ x ∈ A, x = N.root from
      ⟨root ▸ hx,h⟩)
    rw [eq,degrees L hn L.2.1]
    simp

private theorem two_crossings (L : N.legal X) (hn : 3 ≤ X.card)
    (side : N.internalSide X S)
    (minimal : ∀ T, N.internalSide X T → S.card ≤ T.card)
    (na : A.Nonempty) (nb : B.Nonempty) (dis : Disjoint A B) (eq : S = A ∪ B) :
    2 ≤ (N.between A B).card := by
  by_contra lt
  have one : (N.between A B).card ≤ 1 := by omega
  subst S
  obtain ⟨wa,wb⟩ := whole_split side.2.2.2.1 dis one
  have ca := card_pos.mpr na
  have cb := card_pos.mpr nb
  have cnt := card_union_of_disjoint dis
  obtain ⟨la,ea⟩ := smaller L hn side minimal na subset_union_left (by omega) wa
  obtain ⟨lb,eb⟩ := smaller L hn side minimal nb subset_union_right (by omega) wb
  have bound := side.2.2.2.2
  have add := rim_split N dis
  exact disjoint_left.mp dis (ea (by omega)) (eb (by omega))

private theorem split_at_vertex (L : N.legal X) (hn : 3 ≤ X.card)
    (hx : x ∈ N.vertices) (xa : x ∉ A) (xb : x ∉ B)
    (dis : Disjoint A B) (no : ∀ u ∈ A, ∀ v ∈ B, ¬ N.adj u v) :
    (N.between A (insert x B)).card + (N.between B (insert x A)).card ≤ 3 := by
  have eq : N.between A (insert x B) = N.between A {x} := by
    ext e
    have h : e ∉ N.between A B := by rw [no_edges no]; simp
    simp only [between,mem_filter,mem_insert,mem_singleton] at h ⊢
    tauto
  have eq' : N.between B (insert x A) = N.between B {x} := by
    ext e
    have h : e ∉ N.between B A := by rw [between_comm,no_edges no]; simp
    simp only [between,mem_filter,mem_insert,mem_singleton] at h ⊢
    tauto
  have d : Disjoint (N.between A {x}) (N.between B {x}) := by
    rw [disjoint_left]
    rintro ⟨u,v⟩ hu hv
    have du := fun (h : u ∈ A) => disjoint_left.mp dis h
    have dv := fun (h : v ∈ A) => disjoint_left.mp dis h
    simp only [between,mem_filter,mem_singleton] at hu hv
    grind
  have sub : N.between A {x} ∪ N.between B {x} ⊆ N.rim {x} := by
    rintro ⟨u,v⟩ h
    simp only [mem_union,between,rim,crosses,mem_filter,mem_singleton] at h ⊢
    grind
  rw [eq,eq',← card_union_of_disjoint d]
  exact (card_le_card sub).trans (by rw [degrees L hn hx]; split_ifs <;> decide)

private theorem core_blob (L : N.legal X) (hn : 3 ≤ X.card)
    (side : N.internalSide X S)
    (minimal : ∀ T, N.internalSide X T → S.card ≤ T.card) : N.blob S := by
  obtain ⟨z,hz,nr⟩ := side.2.2.1
  have non : S.Nonempty := ⟨z,hz⟩
  have three : 3 ≤ S.card := by
    have pos : 0 < S.card := card_pos.mpr non
    have ne : S.card ≠ 1 := by
      intro eq
      have sing := eq_singleton_iff_unique_mem.mpr
        (And.intro hz (fun y hy => card_le_one_iff.mp eq.le hy hz))
      have bound := side.2.2.2.2
      have nl := disjoint_left.mp side.2.1 hz
      rw [sing,degrees L hn (side.1 hz),ite_eq_right nr,ite_eq_right nl] at bound
      omega
    have nottwo : S.card ≠ 2 := by
      intro eq
      obtain ⟨u,v,uv,ep⟩ := card_eq_two.mp eq
      have dis : Disjoint ({u} : Taxa) {v} := by simp [uv]
      have h := two_crossings L hn side minimal (singleton_nonempty u)
        (singleton_nonempty v) dis (by simpa using ep)
      have hi := pair_cut L u v
      omega
    omega
  refine ⟨side.1,three,⟨non,?_,?_⟩,?_⟩
  · by_contra bad
    obtain ⟨a,b,na,nb,dis,eq,no⟩ := separation (E := N.adj) bad
    have high := two_crossings L hn side minimal na nb dis eq
    rw [no_edges no,card_empty] at high
    omega
  · intro u hu
    by_contra bad
    obtain ⟨a,b,na,nb,dis,eq,no⟩ := separation (E := N.adj) bad
    have notin : u ∉ a ∪ b := by rw [← eq]; simp
    have ua : u ∉ a := fun h : u ∈ a => notin (mem_union_left b h)
    have ub : u ∉ b := fun h : u ∈ b => notin (mem_union_right a h)
    have S' : S = insert u (a ∪ b) := by rw [← eq,insert_erase hu]
    have h1 := two_crossings L hn side minimal na (insert_nonempty u b)
      (by simpa [ua] using dis) (by rw [union_insert]; exact S')
    have h2 := two_crossings L hn side minimal nb (insert_nonempty u a)
      (by simpa [ub] using dis.symm) (by rw [union_insert, union_comm]; exact S')
    have upper := split_at_vertex L hn (side.1 hu) ua ub dis no
    omega
  · intro T ts st ht
    exact (side.2.2.2.1 T ts (three.trans (card_le_card st)) ht z (st hz) hz).antisymm st

theorem no_internal_side (L : N.legal X) (hn : 3 ≤ X.card) (hr : Reduced N) (S : Taxa) :
    ¬ N.internalSide X S := by
  classical
  intro h
  let G := N.vertices.powerset.filter (N.internalSide X)
  obtain ⟨T,hT,minimal⟩ := exists_min_image G card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  have side := (mem_filter.mp hT).2
  have blob := core_blob L hn side (fun U hu => minimal U
    (mem_filter.mpr ⟨mem_powerset.mpr hu.1,hu⟩))
  have low := hr T blob
  have sub : (N.arcs.filter (fun e => e.1 ∈ T ∧ e.2 ∉ T)) ⊆ N.rim T :=
    fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,Or.inl (mem_filter.mp he).2⟩
  have small := (card_le_card sub).trans side.2.2.2.2
  omega

end SimpleTriplets.Network
