module

public import SplitRecall.Graph

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Relation
open Vertex

variable {r p h : ℕ} {u v w a b c : Vertex r p h} {bits : Fin r → Bool}


noncomputable def descendants (bits : Fin r → Bool) (v : Vertex r p h) :=
  univ.filter fun x => Path v (namedVertex bits x)

@[simp] theorem descendant_mem {x : Leaf r p h} :
    x ∈ descendants bits v ↔ Path v (namedVertex bits x) := by simp [descendants]

theorem reaches_name (bits : Fin r → Bool) (u : Vertex r p h) :
    ∃ x, Path u (namedVertex bits x) := by
  induction k : (p+2*r+2+h - height u) using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases t : ∃ x, namedVertex bits x = u
    · obtain ⟨x,rfl⟩ := t
      exact ⟨x,.refl⟩
    push Not at t
    obtain ⟨a,_,e,_⟩ := branch bits u t
    have b : height a ≤ p+2*r+2+h := by cases a <;> simp [height] <;> omega
    obtain ⟨x,j⟩ := ih _ (by have := height_strict e; omega : p+2*r+2+h - height a < n) a rfl
    exact ⟨x,j.head e⟩

private theorem proper_desc (bits : Fin r → Bool) (p : Path a b) (ne : a ≠ b) :
    descendants bits a ≠ descendants bits b := by
  obtain ⟨c,e,q⟩ := p.cases_head.resolve_left ne
  have non (x : _) : namedVertex bits x ≠ a := by
    rintro rfl
    exact named_terminal bits x c e
  obtain ⟨l,r,hl,hr,g⟩ := branch bits a non
  obtain ⟨d,h,n⟩ : ∃ d, parentChild a d ∧ c ≠ d := by
    by_cases u : c=l
    · exact ⟨r,hr,u.symm ▸ g⟩
    exact ⟨l,hl,u⟩
  obtain ⟨x,w⟩ := reaches_name bits d
  intro eq
  have hx : x ∈ descendants bits a := descendant_mem.mpr (w.head h)
  rw [eq,descendant_mem] at hx
  exact siblings e h n (q.trans hx) w

theorem descendants_inj (bits : Fin r → Bool) :
    Function.Injective (descendants (p := p) (h := h) bits) := by
  intro u v e
  obtain ⟨x,h⟩ := reaches_name bits u
  have l : x ∈ descendants bits v := e ▸ descendant_mem.mpr h
  rcases comparable h (descendant_mem.mp l) with p|p
  · exact by_contra fun ne => proper_desc bits p ne e
  exact (by_contra fun ne => proper_desc bits p ne e.symm).symm

theorem split_formula (bits : Fin r → Bool) (e : parentChild u v) :
    awaySide bits (u,v) = (descendants bits v)ᶜ := by
  have prop (a : Vertex r p h) :
      ReflTransGen (fun x y => parentChild x y ∧ (x,y) ≠ (u,v)) root a ↔ ¬ Path v a := by
    constructor
    · intro h
      induction h with
      | refl =>
        intro path
        have s := (height_strict e).trans_le (path_height path)
        simp [root,height] at s
      | @tail x y _ xy ih =>
        intro path
        rcases path.cases_tail with rfl|⟨w,k,s⟩
        · exact xy.2 (Prod.ext (parent_unique xy.1 e) rfl)
        exact ih (parent_unique s xy.1 ▸ k)
    have path := from_root a
    induction path with
    | refl => exact fun _ => .refl
    | @tail x y _ xy ih =>
      intro n
      apply (ih (fun p => n (p.tail xy))).tail
      exact ⟨xy,fun eq => n ((Prod.mk.inj eq).2.symm ▸ ReflTransGen.refl)⟩
  ext x
  rw [mem_compl,descendant_mem]
  simp only [awaySide,mem_filter,mem_univ,true_and,prop]

private theorem card_ge_two {α : Type*} [DecidableEq α] {s : Finset α}
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) : 2 ≤ s.card := by
  have a : ({x,y} : Finset α) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  simpa [ne] using card_le_card a

noncomputable def internal (bits : Fin r → Bool) (p h : ℕ) : Finset (Vertex r p h) :=
  (univ.erase root) \ univ.image (namedVertex bits)

theorem in_internal :
    v ∈ internal bits p h ↔ v ≠ root ∧ ∀ x, namedVertex bits x ≠ v := by
  simp [internal]

theorem internal_split (bits : Fin r → Bool) (k : v ∈ internal bits p h) :
    2 ≤ ((descendants bits v)ᶜ : Finset _).card ∧
      (descendants bits v)ᶜ.card + 2 ≤ Fintype.card (Leaf r p h) := by
  obtain ⟨nr,n⟩ := in_internal.mp k
  constructor
  · have inside (t : Fin (p+4)) (lt : t.val < 2) :
        Sum.inl t ∈ (descendants bits v)ᶜ := by
      have e : parentChild (root : Vertex r p h) (.tip t) := by simp [parentChild,root,attachment,lt]
      rw [mem_compl,descendant_mem]
      intro path
      rcases path.cases_tail with eq|⟨w,s,k⟩
      · exact n _ eq
      have h' : Path v root := parent_unique k e ▸ s
      obtain ⟨_,p⟩ := parent_exists v nr
      have z := (height_strict p).trans_le (path_height h')
      simp [height,root] at z
    exact card_ge_two (inside ⟨0,by omega⟩ (by simp)) (inside ⟨1,by omega⟩ (by simp))
      (by simp)
  obtain ⟨a,b,ha,hb,ne⟩ := branch bits v n
  obtain ⟨x,kx⟩ := reaches_name bits a
  obtain ⟨y,ky⟩ := reaches_name bits b
  have xy : x ≠ y := fun eq => siblings ha hb ne kx (eq.symm ▸ ky)
  have z := card_ge_two (descendant_mem.mpr (kx.head ha)) (descendant_mem.mpr (ky.head hb)) xy
  rw [card_compl]
  have l := card_le_univ (descendants bits v)
  omega

theorem split_image (bits : Fin r → Bool) :
    fullSplits (p := p) (h := h) bits =
      (internal bits p h).image (fun v => (descendants bits v)ᶜ) := by
  ext S
  constructor
  · intro hs
    obtain ⟨ht,_,sz⟩ := mem_filter.mp hs
    obtain ⟨⟨u,v⟩,k,rfl⟩ := mem_image.mp ht
    have e : parentChild u v := (mem_filter.mp k).2
    refine mem_image.mpr ⟨v,in_internal.mpr ⟨Root_ne e,?_⟩,(split_formula bits e).symm⟩
    rintro x rfl
    have sub : descendants bits (namedVertex bits x) ⊆ {x} := by
      intro y hy
      rcases (descendant_mem.mp hy).cases_head with a|⟨w,g,_⟩
      · exact mem_singleton.mpr ((named_injective bits a).symm)
      exact False.elim (named_terminal bits x w g)
    rw [split_formula bits e,card_compl] at sz
    have b := card_le_card sub
    rw [card_singleton] at b
    omega
  intro hs
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  obtain ⟨u,k⟩ := parent_exists _ (in_internal.mp hv).1
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,k⟩,
    split_formula bits k⟩,internal_split bits hv⟩

end SplitRecall
