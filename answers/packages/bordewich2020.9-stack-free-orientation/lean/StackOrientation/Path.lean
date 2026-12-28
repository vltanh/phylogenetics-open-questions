module
public import StackOrientation.Cut
@[expose] public noncomputable section
namespace StackOrientation
open Finset

variable {G H : Graph} {r : ℕ} {e : Arc} {A : Finset Arc}

theorem numbering (s : Simple H) (ha : oriented H r A) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑H.vertices : Set ℕ) ∧ ∀ a ∈ A, f a.1 < f a.2 := by
  obtain ⟨g,hg⟩ := ha.2.2.2
  let m := H.vertices.sup id + 1
  let f := fun v => m*g v + v
  have step (u v) (hu : u ∈ H.vertices) (lt : g u < g v) : f u < f v := by
    have l : u ≤ H.vertices.sup id := le_sup (f:=id) hu
    have q := Nat.mul_le_mul_left m lt
    rw [Nat.mul_succ] at q
    have : u < m := Nat.lt_succ_of_le l
    unfold f
    omega
  refine ⟨f,?_,fun a h => step _ _ (s.endpoints (ha.1 _ h)).1 (hg a h)⟩
  intro u hu v hv eq
  rcases lt_trichotomy (g u) (g v) with h|h|h
  · exact ((step u v hu h).ne eq).elim
  · simp [f,h] at eq; exact eq
  exact ((step v u hv h).ne eq.symm).elim

def trail (H : Graph) (A : Finset Arc) (f : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  H.vertices.filter fun u => f u ≤ i ∧ (i = f u ∨ ∃ v ∈ H.vertices, (u,v) ∈ A ∧ i ≤ f v)

theorem interval {f : ℕ → ℕ} {i j k v : ℕ} (a : i ≤ j) (b : j ≤ k)
    (l : v ∈ trail H A f i) (h : v ∈ trail H A f k) : v ∈ trail H A f j := by
  obtain ⟨hv,lo,-⟩ := mem_filter.mp l
  refine mem_filter.mpr ⟨hv,lo.trans a,?_⟩
  rcases (mem_filter.mp h).2.2 with e|⟨w,hw,m,t⟩
  · exact .inl (by omega)
  exact .inr ⟨w,hw,m,b.trans t⟩

theorem path_data (s : Simple H) (ha : oriented H r A) (w : ℕ)
    (limit : ∀ P, Ideal A P → cut A P ≤ w) :
    ∃ T, Valid H T ∧ PathShape T ∧ WidthLE T w ∧
      ∀ {i j k v}, i ≤ j → j ≤ k → v ∈ T.bag i → v ∈ T.bag k → v ∈ T.bag j := by
  obtain ⟨f,inj,top⟩ := numbering s ha
  let m := H.vertices.sup f + 1
  have bd (v) (hv : v ∈ H.vertices) : f v < m := Nat.lt_succ_of_le (le_sup hv)
  let T : Decomp := ⟨m,trail H A f,fun i => i-1,fun a => max (f a.1) (f a.2)⟩
  have vertex (v) (hv : v ∈ H.vertices) : v ∈ T.bag (f v) :=
    mem_filter.mpr ⟨hv,le_rfl,.inl rfl⟩
  have both (u v) (h : (u,v) ∈ A) : u ∈ T.bag (max (f u) (f v)) ∧
      v ∈ T.bag (max (f u) (f v)) := by
    obtain ⟨x,y,-⟩ := s.endpoints (ha.1 _ h)
    have lt : f u < f v := top _ h
    rw [max_eq_right lt.le]
    exact ⟨mem_filter.mpr ⟨x,lt.le,.inr ⟨v,y,h,le_rfl⟩⟩,vertex v y⟩
  refine ⟨T,⟨Nat.succ_pos _,fun i _ hi => Nat.sub_lt hi one_pos,
    fun i _ => filter_subset ..,fun v hv => ⟨f v,bd v hv,vertex v hv⟩,?_,?_⟩,
    fun _ _ _ => rfl,?_,fun a b l h => interval a b l h⟩
  · intro a h
    have eq := s.canon h
    have or' := oriented_pair ha (show edge a.1 a.2 ∈ H.edges by rw [eq]; exact h)
    obtain ⟨u,v,-⟩ := s _ h
    refine ⟨max_lt (bd _ u) (bd _ v),?_⟩
    rcases or' with h|h
    · exact both _ _ h
    simpa only [show T.owner a = max (f a.2) (f a.1) from max_comm ..] using
      (both _ _ h).symm
  · intro i _ j hj v hv
    obtain ⟨l,r⟩ := mem_inter.mp hv
    exact interval (j:=i-1) (by omega) (by omega) r l
  intro i _
  let P := H.vertices.filter fun v => f v < i
  have ideal : Ideal A P := by
    intro a m h
    exact mem_filter.mpr ⟨(s.endpoints (ha.1 _ m)).1,(top _ m).trans (mem_filter.mp h).2⟩
  let B := H.vertices.filter fun v => f v = i
  have small : B.card ≤ 1 := card_le_one.mpr fun u hu v hv => inj
    (mem_filter.mp hu).1 (mem_filter.mp hv).1
    ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  let X := A.filter fun a => a.1 ∈ P ∧ a.2 ∉ P
  have sub : T.bag i ⊆ X.image Prod.fst ∪ B := by
    intro u h
    obtain ⟨hu,lo,t⟩ := mem_filter.mp h
    by_cases q : f u = i
    · exact mem_union_right _ (mem_filter.mpr ⟨hu,q⟩)
    obtain ⟨v,_,p,y⟩ := t.resolve_left (Ne.symm q)
    apply mem_union_left
    refine mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨p,mem_filter.mpr ⟨hu,lt_of_le_of_ne lo q⟩,?_⟩,rfl⟩
    exact fun z => y.not_gt (mem_filter.mp z).2
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans (limit P ideal)) small))

theorem path_bound {G : Graph} {e : Arc} {r : ℕ} {A : Finset Arc}
    (hG : Binary G) (he : e ∈ G.edges) (hr : r ∉ G.vertices)
    (hA : oriented (split G e r) r A) :
    ∃ T, Valid (split G e r) T ∧ PathShape T ∧
      WidthLE T ((leaves G).card + reticLeaves (split G e r) A + «stacks» A) := by
  obtain ⟨T,h,p,w,_⟩ := path_data (split_simple hG.1 he hr) hA _
    (fun _ => prefix_bound hG he hr hA)
  exact ⟨T,h,p,w⟩

theorem input_width {G : Graph} {r s : ℕ} (hG : Binary G)
    (hr : r ∉ G.vertices) (h : Admits G r s) :
    ∃ T, Valid G T ∧ WidthLE T (2 * (leaves G).card + s) := by
  obtain ⟨e,he,A,ha,hs⟩ := h
  have simH := split_simple hG.1 he hr
  have cap := retic_bound simH ha
  rw [split_leaves hG.1 he hr] at cap
  obtain ⟨T,⟨n,p,b,v,o,_⟩,path,w,c⟩ := path_data simH ha _ (fun _ => prefix_bound hG he hr ha)
  let f := fun x => if x = r then e.1 else x
  let link := edge e.2 r
  let D : Decomp := ⟨T.count,fun i => (T.bag i).image f,T.parent,
    fun a => if a = e then T.owner link else T.owner a⟩
  have ident (x) (hx : x ∈ G.vertices) : f x = x := by
    have : x ≠ r := by grind
    simp [f,this]
  have old (x i) (hx : x ∈ G.vertices) (hy : x ∈ T.bag i) : x ∈ D.bag i :=
    mem_image.mpr ⟨x,hy,ident _ hx⟩
  have pair (x) (h : edge x r ∈ (split G e r).edges) :
      T.owner (edge x r) < T.count ∧ x ∈ T.bag (T.owner (edge x r)) ∧
        r ∈ T.bag (T.owner (edge x r)) := by
    have z := o _ h
    rcases edge_cases x r with q|q <;> rw [q] at z ⊢
    · exact z
    exact ⟨z.1,z.2.symm⟩
  have along := (pair e.1 (by simp [split])).2
  refine ⟨D,⟨n,p,?_,?_,?_,?_⟩,?_⟩
  · intro i hi x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp (b _ hi hy) with eq|mem
    · simpa [eq,f] using (hG.1 _ he).1
    rw [ident _ mem]
    exact mem
  · intro x hx
    obtain ⟨i,hi,m⟩ := v _ (mem_insert_of_mem hx)
    exact ⟨i,hi,old _ _ hx m⟩
  · intro a ha'
    obtain ⟨u,z,-⟩ := hG.1 _ ha'
    change (if a = e then T.owner link else T.owner a) < T.count ∧
      a.1 ∈ D.bag (if a = e then T.owner link else T.owner a) ∧
      a.2 ∈ D.bag (if a = e then T.owner link else T.owner a)
    split
    next eq =>
      subst a
      obtain ⟨m,l,t⟩ := pair e.2 (by simp [split])
      exact ⟨m,mem_image.mpr ⟨r,t,by simp [f]⟩,old _ _ z l⟩
    next ne =>
      obtain ⟨m,l,t⟩ := o a (by simp [split,ne,ha'])
      exact ⟨m,old _ _ u l,old _ _ z t⟩
  · intro i hi j hj x hx
    obtain ⟨l,t⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp l
    obtain ⟨z,hz,eq⟩ := mem_image.mp t
    have pp : D.parent i = i-1 := path _ hi (by omega)
    rw [pp]
    by_cases yz : z = y
    · subst z
      exact mem_image.mpr ⟨y,c (by omega) (by omega) hz hy,rfl⟩
    have joint (a) (h : a = e.1 ∨ a = r) : a ∈ T.bag (T.owner (edge e.1 r)) := by
      rcases h with rfl|rfl
      · exact along.1
      exact along.2
    unfold f at eq
    have jz := joint z (by split_ifs at eq <;> grind)
    have jy := joint y (by split_ifs at eq <;> grind)
    by_cases mid : T.owner (edge e.1 r) ≤ i-1
    · exact mem_image.mpr ⟨y,c mid (by omega) jy hy,rfl⟩
    exact mem_image.mpr ⟨z,c (by omega) (by omega) hz jz,eq⟩
  intro i hi
  have := w _ hi
  exact card_image_le.trans (by omega)

end StackOrientation
