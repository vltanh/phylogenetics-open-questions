module

public import HybridBudget.Tables
public import HybridBudget.ConnectLevel

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {W : Type} {D H : W → W → Prop} {σ : W} {A : Finset ℕ}
    {M : ℕ → W} {i : ℕ} {p q : ℕ}

open Sum

def tags (L : ℕ → V) (M : ℕ → W) (A : Finset ℕ) (j : ℕ) :=
  if j ∈ A then inr (M j) else inl (L j)

lemma real_glue (hx : i ∈ A) (g : Real E ρ L (reduced X A i)) (d : Real D σ M A) :
    Real (Connect E D (L i) σ) (inl ρ) (tags L M A) X := by
  have ai := reduced_in i X A
  have c := connect_frame g.toFrame d.toFrame (g.route ai) (fun _ => g.leaf ai)
  refine ⟨c,?_,?_,?_,?_⟩
  · intro j hj
    unfold tags
    split
    next t => exact path_lr.mpr ⟨g.route ai,d.route t⟩
    next t => exact path_ll.mpr (g.route (reduced_outer hj t))
  · intro j v hj e
    unfold tags at e
    by_cases a : j ∈ A
    · rw [ite_eq_left a] at e
      cases v with
      | inl => exact e
      | inr => exact d.leaf a e
    rw [ite_eq_right a] at e
    have vj : j ∈ reduced X A i := reduced_outer hj a
    cases v with
    | inl => exact g.leaf vj e
    | inr =>
      have ji := g.inj vj ai e.1
      subst j
      exact a hx
  · intro j hj
    by_contra no
    change Join _ _ at no
    unfold tags at no
    split at no
    next e => exact (right_join d.toFrame _ |>.mp no) (d.tip e)
    next e => exact (left_join _ |>.mp no) (g.tip (reduced_outer hj e))
  intro u v hu hv e
  unfold tags at e
  split at e <;> split at e
  next a b => exact d.inj a b (inr.inj e)
  · contradiction
  · contradiction
  next a b => exact g.inj (reduced_outer hu a) (reduced_outer hv b) (inl.inj e)

lemma glued_left [Fintype W] (d : Real D σ M A) (h : Path S u (L (retract A i p)))
    (s : Sel D H) : Path (Connect S H (L i) σ) (inl u) (tags L M A p) := by
  unfold tags
  split
  next e =>
    rw [retract,ite_eq_left e] at h
    exact path_lr.mpr ⟨h,s.rooted d.toFrame (d.route e)⟩
  next e =>
    rw [retract,ite_eq_right e] at h
    exact path_ll.mpr h

lemma glued_back (h : Path (Connect S H (L i) σ) (inl u) (tags L M A p)) :
    Path S u (L (retract A i p)) := by
  unfold tags at h
  split at h
  next e =>
    rw [retract,ite_eq_left e]
    exact (path_lr.mp h).1
  next e =>
    rw [retract,ite_eq_right e]
    exact path_ll.mp h

lemma glue_display [Fintype W] (d : Real D σ M A)
    (h : Seen E L (t.rename (retract A i))) :
    Seen (Connect E D (L i) σ) (tags L M A) t := by
  obtain ⟨S,s,u,l,r,o⟩ := h
  obtain ⟨H,v⟩ := exists_sel D
  exact ⟨_,connect_sel s v d.toFrame,inl u,glued_left d l v,glued_left d r v,
    fun p => o (glued_back p)⟩

lemma glue_pair [Fintype W] (d : Real D σ M A)
    (l : t.left ∈ A) (r : t.right ∈ A) (o : t.out ∉ A) :
    Seen (Connect E D (L i) σ) (tags L M A) t := by
  obtain ⟨S,s⟩ := exists_sel E
  obtain ⟨H,v⟩ := exists_sel D
  refine ⟨_,connect_sel s v d.toFrame,inr σ,?_⟩
  simp only [tags,l,r,o,ite_true,ite_false,path_rr,path_rl,not_false_eq_true,and_true]
  exact ⟨v.rooted d.toFrame (d.route l),v.rooted d.toFrame (d.route r)⟩

lemma glue_internal (d : Real D σ M A)
    (l : t.left ∈ A) (r : t.right ∈ A) (o : t.out ∈ A) (h : Seen D M t) :
    Seen (Connect E D (L i) σ) (tags L M A) t := by
  obtain ⟨S,s⟩ := exists_sel E
  obtain ⟨H,v,u,a,b,c⟩ := h
  refine ⟨_,connect_sel s v d.toFrame,inr u,?_⟩
  simp only [tags,l,r,o,ite_true,path_rr]
  exact ⟨a,b,c⟩

lemma graft_raw [Fintype V] [Fintype W] (hx : i ∈ A) (table : TableOn T X) (hn : X.Nonempty)
    (g : Real E ρ L (reduced X A i)) (d : Real D σ M A)
    (outside : ∀ t ∈ T, ¬ (t.left ∈ A ∧ t.right ∈ A) → Seen E L (t.rename (retract A i)))
    (inside : Meets D M (restrictTable T A))
    (ce : Cap E k) (cd : Cap D k) (be : mass E ≤ p) (bd : mass D ≤ q) :
    Feasible X T k (p + q) := by
  refine realize (real_glue hx g d) hn table ?_ (cap_connect d.toFrame ce cd)
    ((mass_connect d.toFrame).trans (Nat.add_le_add be bd))
  intro t ht
  by_cases p : t.left ∈ A ∧ t.right ∈ A
  · by_cases o : t.out ∈ A
    · exact glue_internal d p.1 p.2 o (inside t (mem_restrict.mpr
        ⟨ht,p.1,p.2,o,(table t ht).2.2.2⟩))
    exact glue_pair d p.1 p.2 o
  exact glue_display d (outside t ht p)

lemma graft_budget (hT : TableOn T X) (hS : A ⊆ X) (hsn : SNSet T A)
    (hdom : Dominates T A i) (htree : Feasible A (restrictTable T A) k q)
    (hr : Feasible (reduced X A i) (restrictTable T (reduced X A i)) k p) :
    Feasible X T k (p + q) := by
  obtain ⟨N,L,g,u,cn,bn,_⟩ := to_raw hr
  obtain ⟨B,M,d,t,cb,bb,_⟩ := to_raw htree
  refine graft_raw hdom.1 hT ⟨i,hS hdom.1⟩ g d ?_ t cn cb bn bb
  intro a e z
  have demand : Demands T a := .inl e
  exact u.demand ((demand_restrict (hsn.distinct hdom.1 demand (hT _ e) z)).mpr
    (hdom.rename hsn demand z))

theorem pruneSN {X S : Finset ℕ} {T : Table} {x k r : ℕ}
    (hT : Dense T X) (hS : S ⊆ X) (hsn : SNSet T S)
    (hdom : Dominates T S x) (htree : Feasible S (restrictTable T S) 0 0) :
    Feasible X T k r ↔
      Feasible (insert x (X \ S)) (restrictTable T (insert x (X \ S))) k r := by
  exact ⟨restrictWitness hT.1 (reduced_sub hS hdom.1) ⟨x,reduced_in _ _ _⟩,
    fun h => graft_budget hT.1 hS hsn hdom (htree.mono (Nat.zero_le k) le_rfl) h⟩

end HybridBudget
