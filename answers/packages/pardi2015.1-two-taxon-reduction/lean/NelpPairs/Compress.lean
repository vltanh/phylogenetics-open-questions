import NelpPairs.Paths

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

inductive Fold (v w : Vert n) : WeightedPath n → WeightedPath n → Prop
  | nil : Fold v w [] []
  | keep {i j : Vert n} {a : ℝ} {p q : WeightedPath n} :
    j ≠ v → Fold v w p q → Fold v w ((i,a,j)::p) ((i,a,j)::q)
  | merge {i : Vert n} {a b : ℝ} {p q : WeightedPath n} : w ≠ v →
    Fold v w p q → Fold v w ((i,a,v)::(v,b,w)::p) ((i,a+b,w)::q)

lemma Fold.heads (h : Fold v w p q) : ∀ e ∈ q, ∃ f ∈ p, f.2.2 = e.2.2 := by
  induction h with
  | nil => simp
  | @keep i j a s t ne _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|m
    · exact ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨f,hf,k⟩ := ih e m
    exact ⟨f,List.mem_cons_of_mem _ hf,k⟩
  | @merge i a b s t ne _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|m
    · exact ⟨(v,b,w), by simp, rfl⟩
    obtain ⟨f,hf,k⟩ := ih e m
    exact ⟨f,by simp [hf],k⟩

lemma unchanged (i j : Vert n) (a : ℝ) (iv : i ≠ v) (jv : j ≠ v)
    (h : a ∈ G.weights i j) : a ∈ (collapse G v w).weights i j := by
  simp only [collapse,iv,jv,false_or,ite_false]
  split
  · exact Finset.mem_union_left _ h
  exact h

lemma combined {i : Vert n} {a b : ℝ} (iv : i ≠ v) (wv : w ≠ v)
    (ha : a ∈ G.weights i v) (hb : b ∈ G.weights v w) :
    a+b ∈ (collapse G v w).weights i w := by
  simp only [collapse,iv,wv,false_or,ite_false,ite_true]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)

lemma compress {u x : Vert n} {p : WeightedPath n} (out : ∀ a, arc G v a → a = w)
    (hu : u ≠ v) (hx : x ≠ v) (hp : follows G u x p) :
    ∃ q, follows (collapse G v w) u x q ∧ Fold v w p q := by
  induction p using (measure (fun l : WeightedPath n => l.length)).wf.induction generalizing u with
  | h p ih =>
  cases p with
  | nil => exact ⟨[],nilPath.mpr (nilPath.mp hp),.nil⟩
  | cons e p =>
    obtain ⟨i,a,j⟩ := e
    obtain ⟨rfl,h,t⟩ := consPath.mp hp
    by_cases jv : j = v
    · subst j
      cases p with
      | nil => exact (hx (nilPath.mp t).symm).elim
      | cons e p =>
        obtain ⟨l,b,k⟩ := e
        obtain ⟨rfl,hb,kp⟩ := consPath.mp t
        have kw := out k ⟨_,hb⟩
        subst k
        have wv : w ≠ v := by
          intro eq
          subst w
          clear h hu
          suffices ∀ s, follows G v x s → False from this p kp
          intro s
          induction s with
          | nil => exact fun z => hx (nilPath.mp z).symm
          | cons f s ih =>
            obtain ⟨z,r,y⟩ := f
            intro h
            obtain ⟨rfl,hy,ys⟩ := consPath.mp h
            exact ih (out y ⟨r,hy⟩ ▸ ys)
        obtain ⟨q,hq,cf⟩ := ih p (by exact Nat.lt_succ_of_lt (Nat.lt_succ_self p.length)) wv kp
        exact ⟨_,consPath.mpr ⟨rfl,combined hu wv h hb,hq⟩,.merge wv cf⟩
    obtain ⟨q,hq,cf⟩ := ih p (by exact Nat.lt_succ_self p.length) jv t
    exact ⟨_,consPath.mpr ⟨rfl,unchanged _ _ _ hu jv h,hq⟩,.keep jv cf⟩

lemma shrink (c : Suppress G H) (hu : u ∈ H.vertices) (hx : x ∈ H.vertices)
    (hp : follows G u x p) :
    ∃ q, follows H u x q ∧ ∀ e ∈ q, ∃ f ∈ p, f.2.2 = e.2.2 := by
  obtain ⟨v,w,_,_,_,out,rfl⟩ := c
  obtain ⟨q,hq,f⟩ := compress out (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hx).1 hp
  exact ⟨q,hq,f.heads⟩

end NelpPairs.Trace
