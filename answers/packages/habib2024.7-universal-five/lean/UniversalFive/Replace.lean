module
public import UniversalFive.Cherry
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T S : Profile n} {X : Finset (Fin n)} {a b x i j k : Fin n}

theorem Cherry.translate (h : binary T) (c : Cherry T X a b)
    (q : T b i j k) (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
    (ab : a ≠ b) (ai : a ≠ i) : T a i j k := by
  obtain ⟨bi,bj,bk,ij,ik,jk⟩ := h.dist q
  have aj : a ≠ j := by
    rintro rfl
    exact h.thin q (h.left (c hi hk (by unfold distinct; tauto)))
  have ak : a ≠ k := by
    rintro rfl
    exact h.thin (h.right q) (h.left (c hi hj (by unfold distinct; tauto)))
  rcases h.sat (h.left q) ai ab aj ak with u|u
  · exact h.left u
  exact (h.thin (h.right (h.left u))
    (h.left (c hi hj (by unfold distinct; tauto)))).elim

theorem restore (ht : binary T) (hs : binary S) (ha : a ∈ X) (hb : b ∉ X)
    (c : Cherry T (insert b X) a b) (d : Cherry S (insert b X) a b)
    (m : Match T S X) : Match T S (insert b X) := by
  have ne : a ≠ b := by rintro rfl; contradiction
  have move {i j k} (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X) (q : T b i j k) :
      S b i j k := by
    by_cases e : i = a
    · subst i
      exact (d.flip hs) (mem_insert_of_mem hj) (mem_insert_of_mem hk) (ht.dist q)
    have u := c.translate ht q (mem_insert_of_mem hi) (mem_insert_of_mem hj)
      (mem_insert_of_mem hk) ne (Ne.symm e)
    exact (d.flip hs).translate hs (m ha hi hj hk u) (mem_insert_of_mem hi)
      (mem_insert_of_mem hj) (mem_insert_of_mem hk) ne.symm (ht.dist q).1
  intro i j k l hi hj hk hl q
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := ht.dist q
  simp only [mem_insert] at hi hj hk hl
  rcases hi with e|hi
  · subst i
    exact move (hj.resolve_left ij.symm) (hk.resolve_left ik.symm) (hl.resolve_left il.symm) q
  rcases hj with e|hj
  · subst j
    exact hs.left (move hi (hk.resolve_left jk.symm) (hl.resolve_left jl.symm) (ht.left q))
  rcases hk with e|hk
  · subst k
    exact hs.swap (move (hl.resolve_left kl.symm) hi hj (ht.swap q))
  rcases hl with e|hl
  · subst l
    exact hs.swap (hs.left (move hk hi hj (ht.left (ht.swap q))))
  exact m hi hj hk hl q

def double (D : Dendro n) (a b : Fin n) :=
  Dendro.graft (fun i => if i = b then a else i) D (fun _ => Dendro.comb n)

theorem double_cherry (D : Dendro n) (a b : Fin n) (X : Finset (Fin n)) :
    Cherry (double D a b).tree X a b := by
  intro i j hi hj q
  refine ⟨q,Or.inl ?_⟩
  obtain ⟨ab,ai,aj,bi,bj,_⟩ := q
  simp only [Dendro.near,double,Dendro.graft,ite_eq_right ab,ite_eq_right bi.symm,
    ite_eq_right bj.symm,↓reduceIte,ite_eq_right ai,ite_eq_right aj]
  constructor <;> exact lt_of_lt_of_le (Dendro.below (fun _ => Dendro.comb n) a a b) (Nat.le_add_right _ _)

theorem double_agree (D : Dendro n) (a : Fin n) (hb : b ∉ X) :
    Match (double D a b).tree D.tree X := by
  intro i j k l hi hj hk hl q
  let f (i : Fin n) := if i = b then a else i
  have eq {i} (e : i ∈ X) : f i = i := by simp [f,show i ≠ b by rintro rfl; contradiction]
  have v : distinct (f i) (f j) (f k) (f l) := by
    rw [eq hi,eq hj,eq hk,eq hl]
    exact q.1
  simpa only [eq hi,eq hj,eq hk,eq hl] using Dendro.outer f D (fun _ => Dendro.comb n) v q

theorem represent (h : binary T) (X : Finset (Fin n)) : ∃ D : Dendro n, Match T D.tree X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases small : X.card ≤ 1
    · exact ⟨Dendro.comb n,fun _ _ _ _ ha hb _ _ q =>
        ((h.dist q).1 (card_le_one.mp small _ ha _ hb)).elim⟩
    obtain ⟨a,ha,b,hb,ne,c⟩ := find_cherry h (by omega : 1 < X.card)
    obtain ⟨D,v⟩ := ih _ (erase_ssubset hb)
    have m := (double_agree D a (notMem_erase b X)).reverse
      (double D a b).binary_tree D.binary_tree
    refine ⟨double D a b,?_⟩
    have k : Match T (double D a b).tree (X.erase b) :=
      fun _ _ _ _ i j l o q => m i j l o (v i j l o q)
    have w := restore h (double D a b).binary_tree (mem_erase.mpr ⟨ne,ha⟩)
      (notMem_erase b X) (by rwa [insert_erase hb]) (double_cherry D a b _) k
    rwa [insert_erase hb] at w

theorem new_cherry (h : binary T) (c : Cherry T X a b) (hx : x ∉ X)
    (q : T a x b i) (hi : i ∈ X) : Cherry T (insert x X) a x := by
  obtain ⟨ax,ab,ai,xb,xi,bi⟩ := h.dist q
  have w {j} (hj : j ∈ X) (aj : a ≠ j) (bj : b ≠ j) : T a x b j := by
    by_cases e : j = i
    · rwa [e]
    have jx : j ≠ x := by rintro rfl; contradiction
    rcases h.sat q aj.symm jx bj.symm e with u|u
    · exact (h.thin (c hj hi (by unfold distinct; tauto)) u).elim
    exact u
  intro j k hj hk d
  obtain ⟨_,aj,ak,xj,xk,jk⟩ := d
  have u := (mem_insert.mp hj).resolve_left xj.symm
  have v := (mem_insert.mp hk).resolve_left xk.symm
  by_cases e : b = j
  · subst j; exact w v ak jk
  by_cases g : b = k
  · subst k; exact h.right (w u aj jk.symm)
  exact h.swap (h.transitive (h.swap (w u aj e)) (h.swap (w v ak g)) jk)

theorem options (h : binary T) (c : Cherry T X a b) (hx : x ∉ X) :
    Cherry T (insert x X) a b ∨ Cherry T (insert x X) a x ∨ Cherry T (insert x X) b x := by
  by_cases z : ∀ i ∈ X, distinct a b x i → T a b x i
  · left
    intro i j hi hj q
    rcases mem_insert.mp hi with e|e
    · subst i; exact z j ((mem_insert.mp hj).resolve_left q.2.2.2.2.2.symm) q
    rcases mem_insert.mp hj with v|v
    · subst j; exact h.right (z i e (by unfold distinct at *; tauto))
    exact c e v q
  push Not at z
  obtain ⟨i,hi,d,no⟩ := z
  rcases (h.resolve d).resolve_left no with q|q
  · exact Or.inr (Or.inl (new_cherry h c hx q hi))
  exact Or.inr (Or.inr (new_cherry h (c.flip h) hx (h.swap q) hi))

end UniversalFive
