module

public import MasnHardness.Paths

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}
  {T : Network W α} {x y z : W}

lemma tree_comparable (ht : IsTree T) (h : Reach T x z) (g : Reach T y z) :
    Reach T x y ∨ Reach T y x := by
  induction h with
  | refl => exact Or.inr g
  | @tail w z h e ih =>
    rcases g.cases_tail with rfl|⟨p,r,q⟩
    · exact Or.inl (h.tail e)
    · obtain rfl := tree_parent ht e q
      exact ih r

lemma sib_excl (ht : IsTree T) (e : Edge T x y) (f : Edge T x z) (ne : y ≠ z) :
    ¬ Reach T y z := by
  intro h
  rcases h.cases_tail with g|⟨p,r,g⟩
  · exact ne g.symm
  · obtain rfl := tree_parent ht f g
    exact T.acyclic _ (edge_reach_strict e r)

def Image.region (D : Image N T) (x : W) : Set V :=
  { z | ∃ y ∈ T.vertices, Reach T x y ∧ belongs T D.f D.p y z }

lemma Image.here (D : Image N T) (h : x ∈ T.vertices) : D.f x ∈ D.region x :=
  ⟨_,h,.refl,.inl rfl⟩

lemma Image.down (D : Image N T) (h : Edge T x y) : D.region y ⊆ D.region x := by
  rintro w ⟨t,m,r,b⟩
  exact ⟨t,m,.head h r,b⟩

lemma Image.apart (D : Image N T) (ht : IsTree T)
    (e : Edge T x y) (f : Edge T x z) (ne : y ≠ z) :
    Disjoint (D.region y) (D.region z) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨i,mi,ri,bi⟩ ⟨j,mj,rj,bj⟩
  obtain rfl := D.own i mi j mj w bi bj
  exact (tree_comparable ht ri rj).elim (sib_excl ht e f ne) (sib_excl ht f e ne.symm)

lemma Image.first (D : Image N T) (e : Edge T x y)
    (h : Span N (D.region y) (D.f y) t) :
    ∃ v, Edge N (D.f x) v ∧ Span N (D.region y) v t := by
  have ⟨ne,g⟩ := D.route _ _ e
  have m : ∀ w ∈ D.p (x,y), w ∈ D.region y :=
    fun w h => ⟨_,edge_dst e,.refl,.inr ⟨x,e,h⟩⟩
  generalize D.p (x,y) = p at ne g m
  cases p with
  | nil => contradiction
  | cons z p => exact ⟨z,g.1,Lane.prepend g.2 h (m _ (by simp))
      (fun v hv => m v (List.mem_cons_of_mem _ hv))⟩

lemma Image.unary (D : Image N T) (e : Edge T x y)
    (h : Span N (D.region y) (D.f y) t) : Span N (D.region x) (D.f x) t := by
  obtain ⟨u,m,h⟩ := D.first e h
  exact .pass (D.here (edge_src e)) m (h.mono (D.down e))

lemma Image.binary (D : Image N T) (ht : IsTree T)
    (e : Edge T x y) (f : Edge T x z) (ne : y ≠ z)
    (hl : Span N (D.region y) (D.f y) l) (hr : Span N (D.region z) (D.f z) r) :
    Span N (D.region x) (D.f x) (.fork l r) := by
  obtain ⟨u,m,h⟩ := D.first e hl
  obtain ⟨v,n,g⟩ := D.first f hr
  exact .fork (D.here (edge_src e)) m n (D.down e) (D.down f) (D.apart ht e f ne) h g

def Desc (T : Network W α) (x : W) := T.vertices.filter fun z => Reach T x z

lemma desc_lt (e : Edge T x y) : (Desc T y).card < (Desc T x).card := by
  apply card_lt_card
  constructor
  · simp only [Desc,subset_iff,mem_filter]
    rintro v ⟨h,g⟩
    exact ⟨h,.head e g⟩
  · intro sub
    have h := sub (show x ∈ Desc T x from mem_filter.mpr ⟨edge_src e,.refl⟩)
    exact T.acyclic _ (edge_reach_strict e (mem_filter.mp h).2)

variable [DecidableEq α]

def below (T : Network W α) (x : W) :=
  (Labels T).filter fun a => ∃ z, Reach T x z ∧ T.label z = some a

lemma below_iff : a ∈ below T x ↔ ∃ z, Reach T x z ∧ T.label z = some a := by
  rw [below,mem_filter,and_iff_right_of_imp]
  rintro ⟨v,_,h⟩
  exact label_in h

lemma below_tip (h : T.label x = some a) : below T x = {a} := by
  ext b
  rw [below_iff,mem_singleton]
  constructor
  · rintro ⟨z,r,g⟩
    obtain rfl := reach_of_sink h r
    exact Option.some.inj (g.symm.trans h)
  · rintro rfl
    exact ⟨_,.refl,h⟩

lemma below_edge (e : Edge T x y) :
    a ∈ below T x ↔ ∃ z, Edge T x z ∧ a ∈ below T z := by
  simp only [below_iff]
  constructor
  · rintro ⟨w,r,g⟩
    rcases r.cases_head with rfl|⟨v,f,q⟩
    · rw [edge_unmarked e] at g
      contradiction
    · exact ⟨v,f,w,q,g⟩
  · rintro ⟨v,f,w,q,g⟩
    exact ⟨w,.head f q,g⟩

lemma below_root (T : Network W α) : below T T.root = Labels T := by
  ext b
  rw [below_iff,labels_iff]
  exact ⟨fun ⟨v,_,g⟩ => ⟨v,g⟩, fun ⟨v,h⟩ => ⟨v,T.rooted _ (lab_mem h),h⟩⟩

omit [DecidableEq α] in
lemma degree_cases (h : x ∈ T.vertices) :
    (∃ a, T.label x = some a) ∨
    (∃ y, Edge T x y ∧ ∀ z, Edge T x z → z = y) ∨
    (∃ y z, Edge T x y ∧ Edge T x z ∧ y ≠ z ∧ ∀ w, Edge T x w → w = y ∨ w = z) := by
  have hh : (outgoing T.arcs x).card ≤ 2 := T.bounded_outdegree x h
  have f : ∀ e ∈ outgoing T.arcs x, e.1 = x ∧ Edge T x e.2 := by
    intro e he
    have h := mem_filter.mp he
    exact ⟨h.2,by rw [← h.2];exact h.1⟩
  have g : ∀ w, Edge T x w → (x,w) ∈ outgoing T.arcs x :=
    fun _ e => mem_filter.mpr ⟨e,rfl⟩
  interval_cases eq : (outgoing T.arcs x).card
  · exact Or.inl ((T.sink_iff x).mpr ⟨h,eq⟩)
  · obtain ⟨e,u⟩ := card_eq_one.mp eq
    refine Or.inr (Or.inl ⟨e.2,(f e (by simp [u])).2,?_⟩)
    intro z ez
    have h := g z ez
    rw [u,mem_singleton] at h
    exact congrArg Prod.snd h
  · obtain ⟨e,p,ne,u⟩ := card_eq_two.mp eq
    obtain ⟨s,l⟩ := f e (by simp [u])
    obtain ⟨t,r⟩ := f p (by simp [u])
    refine Or.inr (Or.inr ⟨e.2,p.2,l,r,fun h => ne (Prod.ext (s.trans t.symm) h),?_⟩)
    intro w ew
    have h := g w ew
    rw [u,mem_insert,mem_singleton] at h
    exact h.imp (congrArg Prod.snd) (congrArg Prod.snd)

variable {X : Type} [DecidableEq X] {M : Network X α}

lemma read_form (hn : Image N T) (hm : Image M T) (ht : IsTree T)
    (x : W) (hx : x ∈ T.vertices) :
    ∃ t : Form α, t.tags = below T x ∧ Span N (hn.region x) (hn.f x) t ∧
      Span M (hm.region x) (hm.f x) t := by
  rcases degree_cases hx with ⟨a,h⟩|⟨y,e,all⟩|⟨y,z,e,f,ne,all⟩
  · exact ⟨.leaf a,(below_tip h).symm,.tip (hn.here hx) (hn.labels _ _ h),
      .tip (hm.here hx) (hm.labels _ _ h)⟩
  · obtain ⟨l,hl,n,m⟩ := read_form hn hm ht y (edge_dst e)
    refine ⟨l,?_,hn.unary e n,hm.unary e m⟩
    ext a
    rw [hl,below_edge e]
    exact ⟨fun h => ⟨y,e,h⟩,fun ⟨w,g,q⟩ => all w g ▸ q⟩
  · obtain ⟨l,hl,n,m⟩ := read_form hn hm ht y (edge_dst e)
    obtain ⟨r,hr,k,p⟩ := read_form hn hm ht z (edge_dst f)
    refine ⟨.fork l r,?_,hn.binary ht e f ne n k,hm.binary ht e f ne m p⟩
    ext a
    rw [Form.tags,hl,hr,mem_union,below_edge e]
    constructor
    · exact fun h => h.elim (fun g => ⟨y,e,g⟩) (fun g => ⟨z,f,g⟩)
    · rintro ⟨w,g,q⟩
      rcases all w g with rfl|rfl
      · exact Or.inl q
      · exact Or.inr q
termination_by (Desc T x).card
decreasing_by all_goals apply desc_lt; assumption

lemma display_common {U : Network ℕ α} (h : Displays N U) (g : Displays M U) :
    ∃ t : Form α, t.tags = Labels U ∧ realizes N t ∧ realizes M t := by
  obtain ⟨n⟩ := of_display h
  obtain ⟨m⟩ := of_display g
  obtain ⟨t,ht,x,y⟩ := read_form n m h.1 _ U.root_mem
  exact ⟨t,ht.trans (below_root U),x.anywhere,y.anywhere⟩

end
end MasnHardnessChallenge
