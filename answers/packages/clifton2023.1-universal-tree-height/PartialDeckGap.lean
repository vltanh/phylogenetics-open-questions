module
public import UniversalHeight

@[expose] public section
namespace UniversalHeight.PartialDeck
open LeafGrowth

structure Site where
  depth : ℕ
  leaves : ℕ
  height : ℕ
deriving DecidableEq

def lift (v : Site) : Site := ⟨v.depth+1,v.leaves,v.height⟩
def here (A B : Tree) : Site := ⟨0, leaves (.node A B), height (.node A B)⟩

/-- Branches whose two child subtrees both contain a caterpillar of height k. -/
def sites (k : ℕ) : Tree → List Site
  | .leaf => []
  | .node A B =>
    (if k≤height A ∧ k≤height B then [here A B] else []) ++
    ((sites k A ++ sites k B).map lift)

private theorem child_mem {k v A B} (h:v∈sites k A ∨ v∈sites k B) :
    lift v∈sites k (.node A B) :=
  List.mem_append_right _ (List.mem_map.mpr ⟨v,List.mem_append.mpr h,rfl⟩)

private theorem root_mem {k A B} (a:k≤height A) (b:k≤height B) :
    here A B∈sites k (.node A B) := by simp [sites,a,b]

private theorem support_bound (k : ℕ) (T : Tree) :
    1 + height T + k*(sites k T).length ≤ leaves T := by
  induction T with
  | leaf => simp [height,leaves,sites]
  | node A B la lb =>
    by_cases both : k≤height A ∧ k≤height B
    · have a := both.1; have b := both.2
      simp [sites,both,height,leaves,Nat.mul_add];omega
    · simp [sites,both,height,leaves,Nat.mul_add];omega

private theorem site_room (k : ℕ) (T : Tree) (v : Site) (member : v∈sites k T) :
    v.depth+v.leaves≤leaves T ∧ v.depth+v.height≤height T := by
  induction T generalizing v with
  | leaf => simp [sites] at member
  | node A B ia ib =>
    rcases List.mem_append.mp member with m|m
    · split_ifs at m with both
      · simp only [List.mem_singleton] at m
        subst v; simp [here]
      · simp at m
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
      rcases List.mem_append.mp hs with a|b
      · have := ia _ a; have := leaves_pos B; simp only [lift,leaves,height];omega
      · have := ib _ b; have := leaves_pos A; simp only [lift,leaves,height];omega

def extend : ℕ → Tree → Tree
  | 0,T => T
  | j+1,T => .node .leaf (extend j T)

theorem extend_size (d : ℕ) (T : Tree) : leaves (extend d T)=d+leaves T := by
  induction d with | zero => simp [extend] | succ _ ih => simp only [extend,leaves,ih];omega

theorem extend_height (d : ℕ) (T : Tree) : height (extend d T)=d+height T := by
  induction d with | zero => simp [extend] | succ _ ih => simp [extend,height,ih];omega

private theorem locate (k s t : ℕ) (small : k≤s) (large : k≤t) (T : Tree)
    (e : Emb (.node (cat s) (cat t)) T) :
    ∃ v∈sites k T, s+t+2≤v.leaves ∧ max s t+1≤v.height := by
  induction T with
  | leaf => cases e
  | node A B ia ib =>
    cases e with
    | left em =>
      obtain ⟨v,mem,l,h⟩ := ia em
      exact ⟨lift v,child_mem (Or.inl mem),l,h⟩
    | right em =>
      obtain ⟨v,mem,l,h⟩ := ib em
      exact ⟨lift v,child_mem (Or.inr mem),l,h⟩
    | branch a b =>
      have u := a.height_le; have v := b.height_le
      have w := a.leaves_le; have x := b.leaves_le
      simp only [cat_height,cat_size] at u v w x
      refine ⟨here A B,root_mem (small.trans u) (large.trans v),?_⟩
      simp only [here,leaves,height];omega
    | flip a b =>
      have u := a.height_le; have v := b.height_le
      have w := a.leaves_le; have x := b.leaves_le
      simp only [cat_height,cat_size] at u v w x
      refine ⟨here A B,root_mem (large.trans u) (small.trans v),?_⟩
      simp only [here,leaves,height];omega

private theorem deep_site (k d : ℕ) (T : Tree)
    (e : Emb (extend d (.node (cat k) (cat k))) T) : ∃ v∈sites k T, d≤v.depth := by
  induction d generalizing T with
  | zero =>
    obtain ⟨v,m,_⟩ := locate k k k le_rfl le_rfl T e
    exact ⟨v,m,Nat.zero_le _⟩
  | succ d ih =>
    cases T with
    | leaf => cases e
    | node A B =>
      rcases pendant_child e with a|b
      · obtain ⟨v,m,lo⟩ := ih A a
        exact ⟨lift v,child_mem (Or.inl m),Nat.succ_le_succ lo⟩
      · obtain ⟨v,m,lo⟩ := ih B b
        exact ⟨lift v,child_mem (Or.inr m),Nat.succ_le_succ lo⟩

/-- A family of three shapes, each on 3(k+1) leaves. -/
def covers (k : ℕ) (T : Tree) :=
  Emb (cat (3*k+2)) T ∧ Emb (extend (k+1) (.node (cat k) (cat k))) T ∧
    Emb (.node (cat k) (cat (2*k+1))) T

theorem demand_sizes (k : ℕ) :
    leaves (cat (3*k+2)) = 3*(k+1) ∧
    leaves (extend (k+1) (.node (cat k) (cat k))) = 3*(k+1) ∧
    leaves (.node (cat k) (cat (2*k+1))) = 3*(k+1) := by
  simp only [cat_size,extend_size,leaves];omega

/-- A host below the height-constrained minimum contains just one branching
point capable of accounting for the two large forks. -/
theorem forced (k : ℕ) (positive : 0<k) (T : Tree) (H : covers k T)
    (short : leaves T < 5*k+3) : 4*k+4≤leaves T ∧ 3*k+3≤height T := by
  obtain ⟨c,b,d⟩ := H
  have ht := (cat_display ..).mp c
  have bound := support_bound k T
  have one : (sites k T).length≤1 := by
    by_contra! two
    have big := Nat.mul_le_mul_left k (show 2≤(sites k T).length by omega)
    omega
  obtain ⟨v,vm,deep⟩ := deep_site k (k+1) T b
  obtain ⟨w,wm,size,depth⟩ := locate k k (2*k+1) le_rfl (by omega) T d
  have same : v=w := by
    cases hs : sites k T with
    | nil => simp [hs] at vm
    | cons z rest =>
      have nil : rest=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [hs,List.length_cons] at one;omega
      simp [hs,nil] at vm wm
      exact vm.trans wm.symm
  subst w
  have room := site_room k T v vm;omega

private theorem within (d : ℕ) {A B : Tree} (em : Emb A B) : Emb A (extend d B) := by
  induction d with | zero => exact em | succ d ih => exact .right ih

private theorem expanded (d : ℕ) {A B : Tree} (em : Emb A B) :
    Emb (extend d A) (extend d B) := by
  induction d with | zero => exact em | succ d ih => exact .branch (.leaf _) ih

def freeHost (k : ℕ) := extend (k+1) (.node (cat k) (cat (2*k+1)))
def shortHost (k : ℕ) := extend k (.node (cat k) (.node (cat k) (cat (2*k))))

theorem free_witness (k : ℕ) : covers k (freeHost k) ∧ leaves (freeHost k)=4*k+4 := by
  have h : height (freeHost k)=3*k+3 := by simp only [freeHost,extend_height,height,cat_height]; omega
  have same (j) : Emb (cat j) (cat j) := (cat_display ..).mpr ((cat_height _).ge)
  have embeds : Emb (cat k) (cat (2*k+1)) := (cat_display ..).mpr (by rw [cat_height];omega)
  exact ⟨⟨(cat_display ..).mpr (by omega),expanded _ (.branch (same _) embeds),
    within _ (.branch (same _) (same _))⟩,by simp only [freeHost,extend_size,leaves,cat_size];omega⟩

theorem short_witness (k : ℕ) : covers k (shortHost k) ∧ leaves (shortHost k)=5*k+3 ∧
    height (shortHost k)=3*k+2 := by
  have h : height (shortHost k)=3*k+2 := by simp only [shortHost,extend_height,height,cat_height];omega
  have same : Emb (cat k) (cat k) := (cat_display ..).mpr ((cat_height _).ge)
  have inner : Emb (.node (cat k) (cat k)) (.node (cat k) (cat (2*k))) :=
    .branch same ((cat_display ..).mpr (by rw [cat_height];omega))
  have lift' (d : ℕ) (T:Tree) : extend (d+1) T=extend d (.node .leaf T) := by
    induction d with | zero => rfl | succ d ih => exact congrArg (LeafGrowth.Tree.node LeafGrowth.Tree.leaf) ih
  refine ⟨⟨(cat_display ..).mpr h.ge,?_,?_⟩,?_,h⟩
  · rw [lift']; exact expanded _ (.branch (.leaf _) inner)
  · apply within; exact .branch same ((cat_display ..).mpr (by simp only [height,cat_height];omega))
  · simp only [shortHost,extend_size,leaves,cat_size];omega

/-- For every a ≥ 2 this three-shape family costs exactly 4a unrestricted,
and exactly 5a−2 at height 3a−1 (here a=k+1). -/
theorem sharp_gap (k : ℕ) (hk : 1≤k) :
    (∃ T, covers k T ∧ leaves T=4*k+4) ∧ (∀ T, covers k T → 4*k+4≤leaves T) ∧
    (∃ T, covers k T ∧ leaves T=5*k+3 ∧ height T=3*k+2) ∧
    (∀ T, covers k T → height T≤3*k+2 → 5*k+3≤leaves T) := by
  refine ⟨⟨freeHost k,free_witness k⟩,?_,⟨shortHost k,short_witness k⟩,?_⟩
  · intro T h; by_cases le : leaves T < 5*k+3
    · exact (forced k (by omega) T h le).1
    · omega
  · intro T h ht; by_contra! lt
    have := (forced k (by omega) T h lt).2;omega

end UniversalHeight.PartialDeck
