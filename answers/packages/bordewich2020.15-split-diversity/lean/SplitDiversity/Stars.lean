module
public import SplitDiversity.Edges
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {n : ℕ} {G : Finset (Finset (Fin n))} {a b c d : Finset (Fin n)}

theorem read_star (p : Separates (Stars G) a b c d) (ma : a ∈ insert ∅ G)
    (mb : b ∈ insert ∅ G) (mc : c ∈ insert ∅ G) (md : d ∈ insert ∅ G) :
    ∃ i, (i ∈ a ↔ i ∈ b) ∧ (i ∈ a ↔ i ∉ c) ∧ (i ∈ a ↔ i ∉ d) := by
  obtain ⟨A,m,h⟩ := p
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have u (S) (g : S ∈ insert ∅ G) : S ∈ G.filter (fun e => i ∈ e) ↔ i ∈ S := by
    rcases mem_insert.mp g with rfl|k <;> simp [*]
  rw [u a ma,u b mb,u c mc,u d md] at h
  exact ⟨i,by tauto⟩

theorem star_characterization (edges : Finset (Finset (Fin n))) (simple : ∀ e ∈ edges, e.card = 2) :
    Weak (insert ∅ edges) (Stars edges) ↔ ¬Triangle edges := by
  constructor
  · rintro w ⟨a,b,c,ab,bc,ac,u,v,t⟩
    have m (i : Fin n) : (edges.filter fun e => i ∈ e) ∈ Stars edges :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    apply forbidden w (mem_insert_self ..) (mem_insert_of_mem u) (mem_insert_of_mem t) (mem_insert_of_mem v)
    · exact ⟨_,m c,.inr (by simp [u,v,t,ac.symm,bc.symm])⟩
    · exact ⟨_,m b,.inr (by simp [u,v,t,ab.symm,bc])⟩
    exact ⟨_,m a,.inr (by simp [u,v,t,ab,ac])⟩
  intro nt
  by_contra h
  obtain ⟨a,ma,b,mb,c,mc,d,md,p,q,r⟩ := triple_of_failure h
  obtain ⟨i,u,v,w⟩ := read_star p ma mb mc md
  obtain ⟨j,f,g,k⟩ := read_star q ma mc mb md
  obtain ⟨l,o,s,t⟩ := read_star r ma md mb mc
  have ij : i ≠ j := by grind
  have il : i ≠ l := by grind
  have jl : j ≠ l := by grind
  have cap (e) (m : e ∈ insert ∅ edges) : ¬(i ∈ e ∧ j ∈ e ∧ l ∈ e) := by
    rcases mem_insert.mp m with rfl|x
    · simp
    rintro ⟨p,q,r⟩
    exact (simple _ x).le.not_gt (two_lt_card.mpr ⟨_,p,_,q,_,r,ij,il,jl⟩)
  have force (x y : Fin n) (ne : x ≠ y)
      (hit : x ∈ a ∧ y ∈ a ∨ x ∈ b ∧ y ∈ b ∨ x ∈ c ∧ y ∈ c ∨ x ∈ d ∧ y ∈ d) :
      {x,y} ∈ edges := by
    have pair (e) (m : e ∈ insert ∅ edges) (g : x ∈ e ∧ y ∈ e) : {x,y} ∈ edges := by
      rcases mem_insert.mp m with rfl|k
      · simp at g
      rw [pair_forced (simple _ k) g.1 g.2 ne]
      exact k
    exact hit.elim (pair _ ma) fun z => z.elim (pair _ mb) (fun z => z.elim (pair _ mc) (pair _ md))
  have ca := cap _ ma
  have cb := cap _ mb
  have cc := cap _ mc
  have cd := cap _ md
  exact not_triangle nt ij jl il (force i j ij (by grind only)) (force j l jl (by grind only))
    (force i l il (by grind only))

end SplitDiversity
