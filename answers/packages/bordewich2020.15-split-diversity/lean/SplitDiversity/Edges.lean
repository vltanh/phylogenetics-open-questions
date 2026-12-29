module
public import SplitDiversity.Pattern
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n : ℕ} {a b c d : Fin n} {G : Finset (Finset (Fin n))}

theorem pair_forced {e : Finset (Fin n)} (h : e.card = 2) (x : a ∈ e) (y : b ∈ e)
    (ne : a ≠ b) : ({a,b} : Finset (Fin n)) = e :=
  eq_of_subset_of_card_le (insert_subset x (singleton_subset_iff.mpr y)) (by rw [card_pair ne,h])

theorem not_triangle (h : ¬Triangle G) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (x : {a,b} ∈ G) (y : {b,c} ∈ G) (z : {a,c} ∈ G) : False :=
  h ⟨a,b,c,ab,bc,ac,x,y,z⟩

theorem not_star (h : ∀ x, (G.filter fun e => x ∈ e).card ≤ 2)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (u : {a,b} ∈ G) (v : {a,c} ∈ G) (w : {a,d} ∈ G) : False := by
  have k (x y : Fin n) (ne : x ≠ y) : ({a,x} : Finset (Fin n)) ≠ {a,y} := by
    intro e
    have f : x ∈ ({a,y} : Finset (Fin n)) := by rw [←e];simp
    have g : y ∈ ({a,x} : Finset (Fin n)) := by rw [e];simp
    simp at f g;grind
  exact (h a).not_gt (two_lt_card.mpr ⟨_,mem_filter.mpr ⟨u,by simp⟩,_,mem_filter.mpr ⟨v,by simp⟩,
    _,mem_filter.mpr ⟨w,by simp⟩,k _ _ bc,k _ _ bd,k _ _ cd⟩)

theorem weak_no_star (h : Weak univ G) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (u : {a,b} ∈ G) (v : {a,c} ∈ G) (w : {a,d} ∈ G) : False := by
  apply forbidden h (mem_univ a) (mem_univ b) (mem_univ c) (mem_univ d)
  · exact ⟨_,u,.inl (by simp [Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd])⟩
  · exact ⟨_,v,.inl (by simp [Ne.symm ab,Ne.symm ad,bc,Ne.symm cd])⟩
  exact ⟨_,w,.inl (by simp [Ne.symm ab,Ne.symm ac,bd,cd])⟩

theorem restricted_pair (simple : ∀ e ∈ G, e.card = 2) (p : Separates G a b c d)
    (ab : a ≠ b) (cd : c ≠ d) : {a,b} ∈ G ∨ {c,d} ∈ G := by
  obtain ⟨e,m,k⟩ := p
  rcases k with ⟨x,y,_,_⟩|⟨_,_,u,v⟩
  · left;rw [pair_forced (simple _ m) x y ab];exact m
  right;rw [pair_forced (simple _ m) u v cd];exact m

theorem edge_side_characterization (edges : Finset (Finset (Fin n)))
    (large : 5 ≤ n) (simple : ∀ e ∈ edges, e.card = 2) :
    Weak univ edges ↔ ¬Triangle edges ∧ ∀ x : Fin n, (edges.filter fun e => x ∈ e).card ≤ 2 := by
  constructor
  · intro h
    constructor
    · rintro ⟨a,b,c,ab,bc,ac,u,v,w⟩
      obtain ⟨d,md,x⟩ := exists_mem_notMem_of_card_lt_card (s:={a,b,c}) (t:=univ)
        (by rw [card_univ,Fintype.card_fin,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩];omega)
      simp at x
      apply forbidden h md (mem_univ a) (mem_univ b) (mem_univ c)
      · exact ⟨_,v,.inr (by simp [x,ab,ac])⟩
      · exact ⟨_,w,.inr (by simp [x,Ne.symm ab,bc])⟩
      exact ⟨_,u,.inr (by simp [x,Ne.symm ac,Ne.symm bc])⟩
    intro a
    by_contra! z
    obtain ⟨e,me,f,mf,g,mg,p,q,t⟩ := two_lt_card.mp z
    have mate (S) (m : S ∈ edges.filter fun e => a ∈ e) :
        ∃ b, a ≠ b ∧ S = {a,b} := by
      obtain ⟨j,i⟩ := mem_filter.mp m
      obtain ⟨b,mb,v⟩ := exists_mem_notMem_of_card_lt_card (s:={a}) (t:=S)
        (by rw [card_singleton,simple _ j];decide)
      have ne := Ne.symm (mt mem_singleton.mpr v)
      exact ⟨b,ne,(pair_forced (simple _ j) i mb ne).symm⟩
    obtain ⟨b,ab,rfl⟩ := mate _ me
    obtain ⟨c,ac,rfl⟩ := mate _ mf
    obtain ⟨d,ad,rfl⟩ := mate _ mg
    exact weak_no_star h ab ac ad (by rintro rfl;contradiction) (by rintro rfl;contradiction)
      (by rintro rfl;contradiction) (mem_filter.mp me).1 (mem_filter.mp mf).1 (mem_filter.mp mg).1
  rintro ⟨nt,ns⟩
  by_contra h
  obtain ⟨a,_,b,_,c,_,d,_,p,q,r⟩ := triple_of_failure h
  obtain ⟨ac,ad,bc,bd⟩ := parts_different p
  obtain ⟨ab,_,_,cd⟩ := parts_different q
  rcases restricted_pair simple p ab cd with u|u <;>
    rcases restricted_pair simple q ac bd with v|v <;>
    rcases restricted_pair simple r ad bc with w|w
  · exact not_star ns bc bd cd u v w
  · exact not_triangle nt ab bc ac u w v
  · exact not_triangle nt ab bd ad u v w
  · rw [pair_comm] at u
    exact not_star ns ac ad cd u w v
  · exact not_triangle nt ac cd ad v u w
  · rw [pair_comm] at v w
    exact not_star ns ab ad bd v w u
  · rw [pair_comm] at u v w
    exact not_star ns ab ac bc w v u
  exact not_triangle nt bc cd bd w u v

end SplitDiversity
