module
public import CherryDeficit.Forced
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree

variable {D : Diagram} {X : Finset ℕ} {x y r i : ℕ} {e : Edge} {f : ℕ → Edge}

theorem lift_cherry {a b} (h : e ∈ cherries a ∨ e ∈ cherries b) :
    e ∈ cherries (fork a b) := by
  cases a <;> cases b <;> simp_all [cherries]

theorem along {g : ℕ → Tree} {s : List ℕ} (m : x ∈ s) (h : e ∈ cherries (g x)) (u) :
    e ∈ cherries (stringTree g u s) := by
  induction s with
  | nil => simp at m
  | cons v s ih =>
    apply lift_cherry
    rcases mem_cons.mp m with rfl|k
    · exact .inr h
    exact .inl (ih k)

def seen (D : Diagram) (f : ℕ → Edge) (e : Edge) (x : ℕ) :=
  ∀ k, D.order.length ≤ D.order.idxOf x + k → e ∈ cherries (treeOf D f k x)

theorem climb (h : Valid X D) (g : properChoice D r f) (m : x ∈ D.order)
    (a : seen D f e x) : e ∈ cherries (treeOf D f D.order.length r) := by
  induction x using WellFounded.induction (measure (fun v => D.order.idxOf v)).wf with
  | h x ih =>
    by_cases eq : x = r
    · subst x;exact a _ (by omega)
    obtain ⟨p,q⟩ := g x m eq
    have lt := (h.2.2.1 _ ((valid_mem h).mp q) _ (mem_iff_getElem?.mpr ⟨_,p⟩)).2
    have keep : x ∈ retained D f (f x).1 := by
      refine mem_map.mpr ⟨(x,(f x).2),mem_filter.mpr ⟨mem_zipIdx_iff_getElem?.mpr p,?_⟩,rfl⟩
      simp [live]
    apply ih _ lt q
    intro k bound
    cases k with
    | zero => have := idxOf_lt_length_iff.mpr m;omega
    | succ k =>
      rw [unfold_tree]
      exact along keep (a k (by omega)) _

theorem zip_later (l : List ℕ) (n : ℕ) :
    (l.zipIdx n).Pairwise (fun a b => a.2 < b.2) := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    rw [zipIdx_cons,pairwise_cons]
    refine ⟨?_,ih _⟩
    rintro ⟨v,j⟩ m
    exact (mem_zipIdx m).1

theorem last_fork (l : List Edge) (p : l.Pairwise fun a b => a.2 < b.2)
    (m : (y,i) ∈ l) (b : ∀ a ∈ l, a.2 ≤ i) {g : ℕ → Tree} (a : g y = leaf y) (u) :
    edge u y ∈ cherries (stringTree g u (l.map Prod.fst)) := by
  induction l with
  | nil => simp at m
  | cons z l ih =>
    obtain ⟨t,q⟩ := pairwise_cons.mp p
    rcases mem_cons.mp m with eq|k
    · subst z
      have emp : l = [] := eq_nil_iff_forall_not_mem.mpr fun w mw =>
        (b w (mem_cons_of_mem _ mw)).not_gt (t w mw)
      rw [emp]
      change edge u y ∈ cherries (fork (leaf u) (g y))
      simp [a,cherries]
    exact lift_cherry (.inl (ih q k (fun w mw => b w (mem_cons_of_mem _ mw))))

theorem cherry_switch (h : Valid X D) (hd : D.order.head? = some r)
    (mx : x ∈ D.order) (my : (D.slots x)[i]? = some y)
    (avoid : ∀ z ∈ D.order, z ≠ r → z ≠ y →
      ∃ u ∈ D.order, u ≠ y ∧ ∃ j, (D.slots u)[j]? = some z ∧ (u = x → j < i)) :
    ∃ t, DiagramDisplays D t ∧ edge x y ∈ cherries t := by
  have yz := h.2.2.1 _ ((valid_mem h).mp mx) _ (mem_iff_getElem?.mpr ⟨_,my⟩)
  have ne : x ≠ y := fun a => yz.2.ne (congrArg (fun v => D.order.idxOf v) a)
  have pick (z) : ∃ a : Edge, (z = y → a = (x,i)) ∧ (z ∈ D.order → z ≠ r →
      (D.slots a.1)[a.2]? = some z ∧ a.1 ∈ D.order ∧ a.1 ≠ y ∧ (a.1 = x → a.2 ≤ i)) := by
    by_cases e : z = y
    · subst z;exact ⟨_,fun _ => rfl,fun _ _ => ⟨my,mx,ne,fun _ => le_rfl⟩⟩
    by_cases m : z ∈ D.order ∧ z ≠ r
    · obtain ⟨u,p,q,j,w,b⟩ := avoid z m.1 m.2 e
      exact ⟨(u,j),fun t => (e t).elim,fun _ _ => ⟨w,p,q,fun t => (b t).le⟩⟩
    exact ⟨(0,0),fun t => (e t).elim,fun a b => (m ⟨a,b⟩).elim⟩
  choose f g k using pick
  have good : properChoice D r f := fun z m n => ⟨(k z m n).1,(k z m n).2.1⟩
  have active {u} (mu : u ∈ X) (a : Edge) (ma : a ∈ (D.slots u).zipIdx.filter (live f u)) :
      u ≠ y ∧ (u = x → a.2 ≤ i) := by
    obtain ⟨p,q⟩ := mem_filter.mp ma
    have z := h.2.2.1 _ mu _ (mem_iff_getElem?.mpr ⟨a.2,mem_zipIdx_iff_getElem?.mp p⟩)
    have nr : a.1 ≠ r := by
      intro t; have := z.2;rw [t,head_rank hd] at this;omega
    have w := (k a.1 ((valid_mem h).mpr z.1) nr).2.2
    rw [show f a.1 = (u,a.2) from of_decide_eq_true q] at w
    exact w
  have empty : retained D f y = [] := by
    have b : (D.slots y).zipIdx.filter (live f y) = [] :=
      eq_nil_iff_forall_not_mem.mpr fun a m => (active yz.1 a m).1 rfl
    simp [retained,b]
  refine ⟨_,⟨r,hd,f,good,Iso.self _⟩,climb h good mx ?_⟩
  intro n len
  cases n with
  | zero => have := idxOf_lt_length_iff.mpr mx;omega
  | succ n =>
    rw [unfold_tree]
    have e : treeOf D f n y = leaf y := by
      cases n with
      | zero => rfl
      | succ n => rw [unfold_tree,empty];rfl
    refine last_fork _ ((zip_later _ _).filter _) (mem_filter.mpr
      ⟨mem_zipIdx_iff_getElem?.mpr my,?_⟩)
      (fun a m => (active ((valid_mem h).mp mx) a m).2 rfl) e _
    exact decide_eq_true (g y rfl)

end CherryDeficit
