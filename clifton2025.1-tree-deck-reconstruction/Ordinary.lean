module
public import MultideckBounds
import Mathlib.Tactic

@[expose] public section
namespace TreeReconstruction.Spine
open LeafGrowth UniversalHeight

/-- A false letter attaches a leaf, a true letter a cherry. -/
def side : Bool→Tree | false=>.leaf | true=>cherry
def cost : Bool→ℕ | false=>1 | true=>2
def wt : List Bool→ℕ | []=>0 | a::w=>cost a+wt w
def tree : List Bool→Tree | []=>cherry | a::w=>.node (side a) (tree w)

theorem side_size (a:Bool) : leaves (side a)=cost a := by cases a <;> rfl
theorem size (w:List Bool) : leaves (tree w)=2+wt w := by
  induction w with
  | nil=>rfl
  | cons a w ih=>simp only [tree,leaves,side_size,ih,wt];omega

/-- A demand of one tip can be supplied by either type of slot. -/
def fits (p h:Bool) := !p || h
def accept (v:List Bool) : List Bool→Bool
  | []=>v.isEmpty
  | h::w=>match v with
    | []=>true
    | p::ps=>if fits p h then accept ps w else accept (p::ps) w
termination_by structural w=>w

private theorem cherry_in (w:List Bool) : Emb cherry (tree w) := by
  induction w with
  | nil=>exact .branch (.leaf _) (.leaf _)
  | cons h w ih=>exact .right ih

private theorem fits_side {p h:Bool} (f:fits p h=true) : Emb (side p) (side h) := by
  cases p <;> cases h <;> first | exact .leaf _ | exact .branch (.leaf _) (.leaf _) | contradiction

private theorem repr_side {t:Tree} (bound:leaves t≤2) :
    code t=code .leaf ∨ code t=code cherry := by
  have one (v:Tree) (h:leaves v≤1) : v=.leaf := by
    cases v with
    | leaf=>rfl
    | node a b=>simp only [leaves] at h;have:=leaves_pos a;have:=leaves_pos b;omega
  cases t with
  | leaf=>exact .inl rfl
  | node a b=>
    simp only [leaves] at bound
    have ha:=leaves_pos a;have hb:=leaves_pos b
    rw [one a (by omega),one b (by omega)];exact .inr rfl

/-- Apart from the leaf, each induced shape on a spine has another such
word as representative, including when the cherry is the only surviving side. -/
theorem represented (w:List Bool) (t:Tree) (e:Emb t (tree w)) :
    code t=code .leaf ∨ ∃v,code t=code (tree v) := by
  have small (t:Tree) (s:leaves t≤2) :
      code t=code .leaf ∨ ∃v,code t=code (tree v) := by
    rcases repr_side s with a|a
    · exact .inl a
    · exact .inr ⟨[],a⟩
  induction w generalizing t with
  | nil=>exact small _ e.leaves_le
  | cons h w ih=>
    have cap:leaves (side h)≤2:=by cases h <;> decide
    have split (a b:Tree) (ha:Emb a (side h)) (hb:Emb b (tree w)) :
        ∃ v,code (.node a b)=code (tree v) := by
      rcases repr_side (ha.leaves_le.trans cap) with a'|a' <;> rcases ih b hb with b'|⟨v,b'⟩
      · exact ⟨[],by simp only [tree,cherry,code,a',b']⟩
      · exact ⟨false::v,by simp only [tree,code,side,a',b']⟩
      · exact ⟨[false],by change fork (code a) (code b)=fork (code .leaf) (code cherry);rw [a',b',fork_comm]⟩
      · exact ⟨true::v,by change fork (code a) (code b)=fork (code cherry) (code (tree v));rw [a',b']⟩
    cases e with
    | leaf=>exact .inl rfl
    | left ea=>exact small _ (ea.leaves_le.trans cap)
    | right eb=>exact ih _ eb
    | branch ea eb=>exact .inr (split _ _ ea eb)
    | flip ea eb=>
      obtain ⟨v,eq⟩:=split _ _ ea eb
      exact .inr ⟨v,by rw [code,fork_comm];exact eq⟩

private theorem subtree_tail {p:Bool} {v:List Bool} {H:Tree} (e:Emb (tree (p::v)) H) : Emb (tree v) H :=
  (emb_iff ..).mpr (children_mem ((emb_iff ..).mp e)).2

private theorem nonempty_size (p:Bool) (v:List Bool) : 3≤leaves (tree (p::v)) := by
  rw [size,wt];cases p <;> simp only [cost] <;> omega

/-- Leaf-induced display between spine trees is precisely greedy dominated
subsequence recognition. The terminal cherry supplies a two-leaf reserve. -/
theorem display_iff (v w:List Bool) : Emb (tree v) (tree w) ↔ accept v w=true := by
  induction w generalizing v with
  | nil=>
    cases v with
    | nil=>exact ⟨fun _=>rfl,fun _=>cherry_in []⟩
    | cons p v=>
      constructor
      · intro e;have h:=e.leaves_le;have:=nonempty_size p v;change _≤2 at h;omega
      · simp [accept]
  | cons h w ih=>
    cases v with
    | nil=>exact ⟨fun _=>rfl,fun _=>cherry_in _⟩
    | cons p v=>
      rw [accept]
      by_cases ok:fits p h=true
      · simp only [ok,ite_true,←ih]
        constructor
        · intro e
          have cap:leaves (side h)≤2:=by cases h <;> decide
          cases e with
          | left e=>have:=nonempty_size p v;have:=e.leaves_le;omega
          | right e=>exact subtree_tail e
          | branch _ e=>exact e
          | flip e _=>
            cases v with
            | nil=>exact cherry_in _
            | cons q v=>have:=nonempty_size q v;have:=e.leaves_le;omega
        · intro e;exact .branch (fits_side ok) e
      · have ph:p=true ∧ h=false:=by cases p <;> cases h <;> simp_all [fits]
        obtain ⟨rfl,rfl⟩:=ph
        simp only [fits,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,←ih]
        constructor
        · intro e;cases e with
          | left ea=>have:=nonempty_size true v;have q:=ea.leaves_le;change _≤1 at q;omega
          | right ea=>exact ea
          | branch ea _=>have q:=ea.leaves_le;change 2≤1 at q;omega
          | flip ea _=>have q:=ea.leaves_le;change _≤1 at q;rw [size] at q;omega
        · exact Emb.right

end TreeReconstruction.Spine
