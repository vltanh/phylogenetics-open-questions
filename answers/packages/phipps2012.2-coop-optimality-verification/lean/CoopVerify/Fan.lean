module

public import CoopVerify.FanDefs
public import CoopVerify.Bridge

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {G : Graph} {x y z a b : Vertex} {p q w : ℝ≥0} {A B : Finset Vertex}
    {α : Type} {D : α → α → ℝ≥0} {f : α → Vertex} {k : ℕ}

lemma PathWeight.last (h : PathWeight G x y p) : Via G x y p y :=
  ⟨p,0,h,.nil _,add_zero _⟩

lemma PathWeight.first (h : PathWeight G x y p) : Via G x y p x :=
  ⟨0,p,.nil _,h,zero_add _⟩

lemma Via.before (g : Link G x y p) (v : Via G y z w a) : Via G x z (p+w) a := by
  obtain ⟨r,s,h,t,rfl⟩ := v
  exact ⟨_,_,.cons g h,t,add_assoc _ _ _⟩

lemma Via.after (v : Via G x y p a) (g : PathWeight G y z w) : Via G x z (p+w) a := by
  obtain ⟨r,s,h,t,rfl⟩ := v
  exact ⟨_,_,h,t.append g,(add_assoc _ _ _).symm⟩

lemma Link.left_mem (e : Link G x y w) : x ∈ vertices G := by
  obtain ⟨u,hu,_,t⟩ := e
  apply List.mem_toFinset.mpr
  refine List.mem_flatMap.mpr ⟨u,hu,?_⟩
  rcases t with ⟨rfl,_⟩ | ⟨_,rfl⟩ <;> simp

lemma PathWeight.crosses (h : PathWeight G x y p) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ u v w, u ∈ A ∧ v ∉ A ∧ Link G u v w ∧ Via G x y p u ∧ Via G x y p v := by
  induction h with
  | nil => exact (hy hx).elim
  | @cons x z y c w g h ih =>
    by_cases hz : z ∈ A
    · obtain ⟨u,v,l,t,m,s,d,q⟩ := ih hz hy
      exact ⟨_,_,_,t,m,s,d.before g,q.before g⟩
    exact ⟨_,_,_,hx,hz,g,(PathWeight.cons g h).first,h.first.before g⟩

lemma incompatible (h : Fits G f D) {s t u v : α} (r : Repels D s t u v)
    (d : Via G (f s) (f t) (D s t) z) (q : Via G (f u) (f v) (D u v) z) : False := by
  obtain ⟨a,b,g,e,rfl'⟩ := d
  obtain ⟨c,i,j,l,w⟩ := q
  apply not_le_of_gt r
  rw [← rfl', ← w]
  apply max_le
  · exact (add_le_add ((h.2 s u).2 (g.append j.reverse))
      ((h.2 t v).2 (e.reverse.append l))).trans_eq (by ac_rfl)
  exact (add_le_add ((h.2 s v).2 (g.append l))
    ((h.2 t u).2 (e.reverse.append j.reverse))).trans_eq (by ac_rfl)

def enough (G : Graph) (A : Finset Vertex) := A.card ≤ (internal G A).card + 1

lemma grow_internal (p : x ∈ A) (s : y ∉ A)
    (g : Link G x y w) : internal G A ⊂ internal G (insert y A) := by
  refine ⟨?_,?_⟩
  · intro e z
    obtain ⟨b,c,t⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨b,mem_insert_of_mem c,mem_insert_of_mem t⟩
  intro back
  obtain ⟨e,z,_,r⟩ := g
  have ins : e ∈ internal G (insert y A) := by
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr z,?_⟩
    rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [p]
  have z := (mem_filter.mp (back ins)).2
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact s z.2
  exact s z.1

lemma enough.insert_vertex (h : enough G A) (p : x ∈ A) (s : y ∉ A)
    (g : Link G x y w) : enough G (insert y A) := by
  have := card_lt_card (grow_internal p s g)
  unfold enough at *
  rw [card_insert_of_notMem s]
  omega

def fan (G : Graph) (f : α → Vertex) (D : α → α → ℝ≥0)
    (u : α) (s : Fin k → α) : Finset Vertex :=
  (vertices G).filter fun a => ∃ i, Via G (f u) (f (s i)) (D u (s i)) a

lemma tips (h : Fits G f D) (u : α) (s : Fin k → α) (i : Fin k) :
    f (s i) ∈ fan G f D u s :=
  mem_filter.mpr ⟨h.1 _,i, (h.2 u (s i)).1.last⟩

lemma fan_mass (h : Fits G f D) (u : α) (s : Fin k → α) (i : Fin k) :
    enough G (fan G f D u s) := by
  set S := fan G f D u s
  have base : f u ∈ S := mem_filter.mpr ⟨h.1 _,i,(h.2 u (s i)).1.first⟩
  suffices aux : ∀ n : ℕ, ∀ X ⊆ S, f u ∈ X → enough G X →
      S.card ≤ X.card + n → enough G S from
    aux S.card {f u} (singleton_subset_iff.mpr base) (mem_singleton_self _)
      (by simp [enough]) (by omega)
  intro n
  induction n with
  | zero =>
    intro X sub _ g z
    rwa [← eq_of_subset_of_card_le sub (by omega)]
  | succ n ih =>
    intro X sub xu g z
    by_cases b : S ⊆ X
    · rwa [show S = X from Subset.antisymm b sub]
    obtain ⟨a,m,t⟩ := not_subset.mp b
    obtain ⟨j,p,q,w,e,eq⟩ := (mem_filter.mp m).2
    obtain ⟨x,y,c,hx,hy,l,_,r⟩ := w.crosses xu t
    have yS : y ∈ S := mem_filter.mpr ⟨l.flip.left_mem,j,eq ▸ r.after e⟩
    apply ih (insert y X) (insert_subset yS sub) (mem_insert_of_mem xu)
      (g.insert_vertex hx hy l)
    rw [card_insert_of_notMem hy]
    omega

lemma extend_colors (g : OneComponent G) (p : A ⊆ vertices G) (q : B ⊆ vertices G)
    (a : A.Nonempty) (d : Disjoint A B) (h : enough G A) (k : enough G B) :
    ∃ X Y, A ⊆ X ∧ B ⊆ Y ∧ X ∪ Y = vertices G ∧ Disjoint X Y ∧ enough G X ∧ enough G Y := by
  suffices aux : ∀ n : ℕ, ∀ X Y, A ⊆ X → B ⊆ Y → X ∪ Y ⊆ vertices G → Disjoint X Y →
      enough G X → enough G Y → (vertices G).card ≤ (X ∪ Y).card + n →
      ∃ R T, A ⊆ R ∧ B ⊆ T ∧ R ∪ T = vertices G ∧ Disjoint R T ∧ enough G R ∧ enough G T from
    aux (vertices G).card A B Subset.rfl Subset.rfl (union_subset p q) d h k (by omega)
  intro n
  induction n with
  | zero =>
    intro X Y ax bys sub dj x y bound
    exact ⟨_,_,ax,bys,eq_of_subset_of_card_le sub (by omega),dj,x,y⟩
  | succ n ih =>
    intro X Y ax bys sub dj x y bound
    by_cases full : vertices G ⊆ X ∪ Y
    · exact ⟨_,_,ax,bys,Subset.antisymm sub full,dj,x,y⟩
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv,z⟩ := not_subset.mp full
    obtain ⟨_,w⟩ := g _ (p hu) _ hv
    obtain ⟨a,b,c,m,r,l,_⟩ := w.crosses (mem_union_left Y (ax hu)) z
    have now := insert_subset l.flip.left_mem sub
    have more : (vertices G).card ≤ (insert b (X ∪ Y)).card + n := by
      rw [card_insert_of_notMem r]
      omega
    rw [mem_union,not_or] at r
    rcases mem_union.mp m with f|f
    · apply ih (insert b X) Y (ax.trans (subset_insert _ _)) bys
        (by simpa using now) (disjoint_insert_left.mpr ⟨r.2,dj⟩)
        (x.insert_vertex f r.1 l) y
      simpa using more
    apply ih X (insert b Y) ax (bys.trans (subset_insert _ _))
      (by simpa using now) (disjoint_insert_right.mpr ⟨r.1,dj⟩)
      x (y.insert_vertex f r.2 l)
    simpa using more

def crossing (G : Graph) (X : Finset Vertex) : Finset Edge :=
  G.toFinset.filter fun e => ¬(e.left ∈ X ↔ e.right ∈ X)

lemma connector_count (h : Fits G f D) (W : FanWitness D k)
    (p : fan G f D W.u W.s ⊆ A) (q : fan G f D W.v W.t ⊆ B) (dj : Disjoint A B) :
    k ≤ (crossing G A).card := by
  have hit (i : Fin k) : ∃ e ∈ crossing G A,
      Via G (f (W.s i)) (f (W.t i)) (D (W.s i) (W.t i)) e.left := by
    have left := p (tips h W.u W.s i)
    have right := disjoint_left.mp dj.symm (q (tips h W.v W.t i))
    obtain ⟨x,y,w,m,r,⟨e,t,_,or⟩,s,z⟩ := (h.2 _ _).1.crosses left right
    refine ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr t,?_⟩,?_⟩
    · rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [m,r]
    rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact s
    exact z
  choose e b d using hit
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ne
    have u := d i
    rw [eq] at u
    exact incompatible h (W.connectors i j ne) u (d j)
  have sub : univ.image e ⊆ crossing G A := image_subset_iff.mpr fun i _ => b i
  simpa [card_image_of_injective _ inj] using card_le_card sub

lemma count_parts (cover : A ∪ B = vertices G) (dj : Disjoint A B)
    (p : enough G A) (q : enough G B) :
    (vertices G).card + (crossing G A).card ≤ G.length + 2 := by
  have a : Disjoint (internal G A) (internal G B) := by
    apply disjoint_left.mpr
    exact fun _ r t => disjoint_left.mp dj (mem_filter.mp r).2.1 (mem_filter.mp t).2.1
  have b : Disjoint (internal G A ∪ internal G B) (crossing G A) := by
    apply disjoint_left.mpr
    intro e m n
    apply (mem_filter.mp n).2
    rcases mem_union.mp m with u|u
    · exact iff_of_true (mem_filter.mp u).2.1 (mem_filter.mp u).2.2
    exact iff_of_false (disjoint_left.mp dj.symm (mem_filter.mp u).2.1)
      (disjoint_left.mp dj.symm (mem_filter.mp u).2.2)
  have sub : internal G A ∪ internal G B ∪ crossing G A ⊆ G.toFinset :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have z := (card_le_card sub).trans (List.toFinset_card_le G)
  rw [card_union_of_disjoint b,card_union_of_disjoint a] at z
  unfold enough at p q
  rw [← cover,card_union_of_disjoint dj]
  omega

lemma fan_count (h : Fits G f D) (g : OneComponent G)
    (W : FanWitness D k) (pos : 0 < k) : (vertices G).card + k ≤ G.length + 2 := by
  let i : Fin k := ⟨0,pos⟩
  have d : Disjoint (fan G f D W.u W.s) (fan G f D W.v W.t) := by
    apply disjoint_left.mpr
    intro z m n
    obtain ⟨a,p⟩ := (mem_filter.mp m).2
    obtain ⟨b,q⟩ := (mem_filter.mp n).2
    exact incompatible h (W.spokes a b) p q
  obtain ⟨X,Y,ax,by',cover,dj,ex,ey⟩ := extend_colors g
    (filter_subset _ _) (filter_subset _ _) ⟨_,tips h _ _ i⟩ d
    (fan_mass h _ _ i) (fan_mass h _ _ i)
  exact (Nat.add_le_add_left (connector_count h W ax by' dj) _).trans
    (count_parts cover dj ex ey)

lemma grow_edges (g : OneComponent G) (p : A ⊆ vertices G) (a : A.Nonempty) :
    (internal G A).card + (vertices G).card ≤ G.length + A.card := by
  suffices z : ∀ n : ℕ, ∀ X ⊆ vertices G, A ⊆ X → (vertices G).card ≤ X.card + n →
      (internal G X).card + (vertices G).card ≤ G.length + X.card from
    z (vertices G).card A p Subset.rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro X _ _ k
    have s : internal G X ⊆ G.toFinset := filter_subset _ _
    have := (card_le_card s).trans (List.toFinset_card_le G)
    omega
  | succ n ih =>
    intro X sub ax k
    by_cases full : vertices G ⊆ X
    · have h : internal G X ⊆ G.toFinset := filter_subset _ _
      exact Nat.add_le_add ((card_le_card h).trans (List.toFinset_card_le G)) (card_le_card full)
    obtain ⟨i,m⟩ := a
    obtain ⟨j,q,t⟩ := not_subset.mp full
    obtain ⟨_,w⟩ := g _ (p m) _ q
    obtain ⟨u,v,r,h,z,l,_⟩ := w.crosses (ax m) t
    have sub' := insert_subset l.flip.left_mem sub
    have m := ih _ sub' (ax.trans (subset_insert _ _)) (by rw [card_insert_of_notMem z]; omega)
    rw [card_insert_of_notMem z] at m
    have := card_lt_card (grow_internal h z l)
    omega

lemma rank_union (G : Graph) (X Y : Finset Vertex) (R T : Finset Edge)
    (g : OneComponent G) (sub : X ∪ Y ⊆ vertices G) (one : (X ∩ Y).card = 1)
    (p : R ⊆ internal G X) (q : T ⊆ internal G Y) (d : Disjoint R T) :
    R.card + T.card + (vertices G).card + 1 ≤ G.length + X.card + Y.card := by
  have a : (X ∪ Y).Nonempty := by
    have := card_le_card (show X ∩ Y ⊆ X ∪ Y from
      (inter_subset_left).trans subset_union_left)
    exact card_pos.mp (by omega)
  have b : R ∪ T ⊆ internal G (X ∪ Y) := by
    intro e z
    rcases mem_union.mp z with r|r
    · obtain ⟨k,m,t⟩ := mem_filter.mp (p r)
      exact mem_filter.mpr ⟨k,mem_union_left _ m,mem_union_left _ t⟩
    obtain ⟨k,m,t⟩ := mem_filter.mp (q r)
    exact mem_filter.mpr ⟨k,mem_union_right _ m,mem_union_right _ t⟩
  have c := card_le_card b
  rw [card_union_of_disjoint d] at c
  have := grow_edges g sub a
  have := card_union_add_card_inter X Y
  omega

end
end CoopVerify
