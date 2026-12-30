module

public import DominantTaxa.Clean

@[expose] public section
namespace DominantTaxa

noncomputable section

open Finset

variable {P Q : Table} {X : Nodes} {a b t x y z : ℕ} {M : Template} {s o : ℕ → ℕ}

private theorem middle (g : Accept M s o a b z) (ab : s a = s b) :
    M.permit (s a) (s a) (s z) ∧ (s a = s z → 2*o z < 2*o a) ∧
      (s a = s z → 2*o z < 2*o a+1) := by
  rw [Accept,← ab] at g
  exact ⟨g.1,fun e => by have := g.2.1 e; omega,fun e => by have := g.2.1 e; omega⟩

private theorem after (ab : s a = s b) (lt : o a < o b)
    (g : z = b ∨ Accept M s o b z a) :
    M.permit (s a) (s z) (s a) ∧ (s a = s a → 2*o a < 2*o a+1) ∧
      (s z = s a → 2*o a < 2*o z) := by
  rcases g with rfl|g
  · rw [← ab]
    exact ⟨M.diagonal _,by omega,by omega⟩
  rw [Accept,← ab] at g
  exact ⟨g.1,by omega,fun h => by have := g.2.2 h; omega⟩

private theorem as_first (p : Fits P X M s o) (q : InsertRows P Q X a b t)
    (f : t ∉ X) (i : a ∈ X) (j : b ∈ X) (ab : s a = s b) (lt : o a < o b)
    (d : Dense Q (insert t X)) (l : y ∈ X) (m : z ∈ X) (obs : Q t y z) :
    Accept M (copySide s a t) (copyPosition o a t) t y z := by
  have ny : y ≠ t := by rintro rfl; contradiction
  have nz : z ≠ t := by rintro rfl; contradiction
  simp only [Accept,copySide,copyPosition,ite_eq_left,ny,nz,ite_false]
  by_cases e : y = a
  · subst y
    have h := q.close z m ((d.1 t (mem_insert_self _ _) a (mem_insert_of_mem i) z
      (mem_insert_of_mem m)).mp obs)
    have u := middle (p.2 _ i _ j _ m h) ab
    exact ⟨u.1,u.2.2,u.2.1⟩
  by_cases n : z = a
  · subst z
    apply after ab lt
    exact (q.first y l obs).imp_right (p.2 _ j _ l _ i)
  obtain ⟨u,v,w⟩ := p.2 _ i _ l _ m ((q.external _ l _ m e n).1 obs)
  exact ⟨u,fun h => by have := v h; omega,fun h => by have := w h; omega⟩

private theorem as_out (p : Fits P X M s o) (q : InsertRows P Q X a b t)
    (f : t ∉ X) (i : a ∈ X) (d : Dense Q (insert t X))
    (l : x ∈ X) (m : y ∈ X) (obs : Q x y t) :
    Accept M (copySide s a t) (copyPosition o a t) x y t := by
  have nx : x ≠ t := by rintro rfl; contradiction
  have ny : y ≠ t := by rintro rfl; contradiction
  have e : x ≠ a := by rintro rfl; exact q.last _ m obs
  have n : y ≠ a := by
    rintro rfl
    exact q.last _ l ((d.1 _ (mem_insert_of_mem l) _ (mem_insert_of_mem m)
      _ (mem_insert_self _ _)).mp obs)
  obtain ⟨u,v,w⟩ := p.2 _ l _ m _ i ((q.external _ l _ m e n).2 obs)
  simp only [Accept,copySide,copyPosition,ite_eq_left,nx,ny,ite_false]
  exact ⟨u,fun h => by have := v h; omega,fun h => by have := w h; omega⟩

theorem restore_fit {P Q : Table} {X : Nodes} {a b t : ℕ} {M : Template} {s o : ℕ → ℕ}
    (p : Fits P X M s o) (q : InsertRows P Q X a b t)
    (f : t ∉ X) (i : a ∈ X) (j : b ∈ X) (ab : s a = s b) (lt : o a < o b)
    (d : Dense Q (insert t X)) :
    Fits Q (insert t X) M (copySide s a t) (copyPosition o a t) ∧
      (insert t X).image (copySide s a t) = X.image s := by
  have ne (v) (u : v ∈ X) : v ≠ t := by rintro rfl; contradiction
  have old (v) (u : v ∈ X) : copySide s a t v = s v := by simp [copySide,ne v u]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx y hy h g
    rw [copyPosition,copyPosition] at g
    split at g <;> split at g <;> try omega
    have lx : x ∈ X := (mem_insert.mp hx).resolve_left (by assumption)
    have ly : y ∈ X := (mem_insert.mp hy).resolve_left (by assumption)
    rw [old x lx,old y ly] at h
    exact p.1 x lx y ly h (by omega)
  · intro x hx y hy z hz obs
    obtain ⟨xy,xz,yz⟩ := d.2.1 _ hx _ hy _ hz obs
    rcases mem_insert.mp hx with rfl|l
    · exact as_first p q f i j ab lt d
        ((mem_insert.mp hy).resolve_left xy.symm) ((mem_insert.mp hz).resolve_left xz.symm) obs
    rcases mem_insert.mp hy with rfl|m
    · obtain ⟨u,v,w⟩ := as_first p q f i j ab lt d l
        ((mem_insert.mp hz).resolve_left yz.symm) ((d.1 _ hx _ hy _ hz).mp obs)
      exact ⟨M.symm _ _ _ u,w,v⟩
    rcases mem_insert.mp hz with rfl|n
    · exact as_out p q f i d l m obs
    obtain ⟨u,v,w⟩ := p.2 _ l _ m _ n (q.old _ l _ m _ n obs)
    simp only [Accept,old x l,old y m,old z n,copyPosition,ne x l,ne y m,ne z n,ite_false]
    exact ⟨u,fun h => by have := v h; omega,fun h => by have := w h; omega⟩
  · rw [image_insert,image_congr old]
    have g : copySide s a t t = s a := by simp [copySide]
    rw [g,insert_eq_of_mem (mem_image_of_mem _ i)]

end

end DominantTaxa
