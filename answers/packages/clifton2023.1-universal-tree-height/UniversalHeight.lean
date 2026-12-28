module
public import Growth.Deck

@[expose] public section
namespace UniversalHeight
open LeafGrowth

def code : Tree→ℕ | .leaf=>0 | .node a b=>fork (code a) (code b)
def height : Tree→ℕ | .leaf=>0 | .node a b=>max (height a) (height b)+1

inductive Emb : Tree→Tree→Prop
  | leaf (T) : Emb .leaf T
  | left {S A B} : Emb S A → Emb S (.node A B)
  | right {S A B} : Emb S B → Emb S (.node A B)
  | branch {S T A B} : Emb S A → Emb T B → Emb (.node S T) (.node A B)
  | flip {S T A B} : Emb T A → Emb S B → Emb (.node S T) (.node A B)

theorem emb_iff (S T:Tree) : Emb S T ↔ code S∈deck T := by
  constructor
  · intro h;induction h with
    | leaf=>exact leaf_mem _
    | left _ ih=>exact mem_merge.mpr (.inl ih)
    | right _ ih=>exact mem_merge.mpr (.inr (.inl ih))
    | branch _ _ a b=>exact mem_merge.mpr (.inr (.inr ⟨_,a,_,b,rfl⟩))
    | flip _ _ a b=>exact mem_merge.mpr (.inr (.inr ⟨_,a,_,b,fork_comm ..⟩))
  · induction T generalizing S with
    | leaf=>
      cases S with
      | leaf=>intro _;exact .leaf _
      | node l r=>simp [code,deck,(fork_pos ..).ne']
    | node l r il ir=>
      intro h
      cases S with
      | leaf=>exact .leaf _
      | node a b=>
        rcases mem_merge.mp h with h|h|⟨i,im,j,jm,eq⟩
        · exact .left (il _ h)
        · exact .right (ir _ h)
        rcases fork_inj eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .branch (il _ im) (ir _ jm)
        · exact .flip (il _ im) (ir _ jm)

def Universal (n:ℕ) (T:Tree) := ∀ S:Tree,leaves S=n → Emb S T

theorem leaves_pos (T:Tree) : 0<leaves T := by induction T <;> simp_all [leaves]
theorem Emb.height_le {S T} (e:Emb S T) : height S≤height T := by induction e <;> simp_all only [height] <;> omega
theorem Emb.leaves_le {S T} (e:Emb S T) : leaves S≤leaves T := by
  induction e <;> simp_all only [leaves] <;> first | omega | exact leaves_pos _
theorem Emb.swapped {S T H} (e:Emb (.node S T) H) : Emb (.node T S) H := by
  apply (emb_iff ..).mpr;rw [code,fork_comm];exact (emb_iff ..).mp e

def cat : ℕ→Tree | 0=>.leaf | j+1=>.node .leaf (cat j)
theorem cat_size (j:ℕ) : leaves (cat j)=j+1 := by induction j <;> simp_all [cat,leaves];omega
theorem cat_height (j:ℕ) : height (cat j)=j := by induction j <;> simp_all [cat,height]
theorem cat_display (j:ℕ) (T:Tree) : Emb (cat j) T ↔ j≤height T := by
  constructor
  · intro e;simpa [cat_height] using e.height_le
  · induction T generalizing j with
    | leaf=>cases j with
      | zero=>intro _;exact .leaf _
      | succ j=>simp [height]
    | node A B ia ib=>
      cases j with
      | zero=>intro _;exact .leaf _
      | succ j=>intro h;simp only [height] at h
                by_cases a:j≤height A
                · exact .flip (ia j a) (.leaf _)
                · exact .branch (.leaf _) (ib j (by omega))

theorem universal_height {n T} (h:Universal (n+1) T) : n≤height T := cat_height n ▸ (h (cat n) (cat_size n)).height_le

def clip : ℕ→Tree→Tree | 0,_=>.leaf | _+1,.leaf=>.leaf | k+1,.node a b=>.node (clip k a) (clip k b)
theorem clip_height (d) (t:Tree) : height (clip d t)≤d := by
  induction d generalizing t with
  | zero=>rfl
  | succ d ih=>cases t with
    | leaf=>simp [clip,height]
    | node a b=>simp only [clip,height];have:=ih a;have:=ih b;omega

theorem clip_leaves (d) (t:Tree) : leaves (clip d t)≤leaves t := by
  induction d generalizing t with
  | zero=>exact leaves_pos t
  | succ d ih=>cases t with
    | leaf=>rfl
    | node a b=>exact Nat.add_le_add (ih a) (ih b)

theorem deck_mono_clip {d e:ℕ} (le:d≤e) (t:Tree) : deck (clip d t)⊆deck (clip e t) := by
  induction d generalizing e t with
  | zero=>
    intro c cm
    have eq:c=0:=by simpa [clip,deck] using cm
    rw [eq];exact leaf_mem _
  | succ d ih=>cases e with
    | zero=>omega
    | succ e=>cases t with
      | leaf=>exact Finset.Subset.rfl
      | node a b=>
        have la:=ih (by omega : d≤e) a
        have rb:=ih (by omega : d≤e) b
        intro c h;apply mem_merge.mpr
        rcases mem_merge.mp h with h|h|⟨i,im,j,jm,eq⟩
        · exact .inl (la h)
        · exact .inr (.inl (rb h))
        · exact .inr (.inr ⟨i,la im,j,rb jm,eq⟩)

theorem Emb.clip_mono {S H:Tree} {d e:ℕ} (h:Emb S (clip d H)) (le:d≤e) : Emb S (clip e H) :=
  (emb_iff ..).mpr (deck_mono_clip le H ((emb_iff ..).mp h))

/-- If a rooted target with an extra sibling tip is displayed, the remainder
of the target must occur inside one of the host's two root branches. -/
theorem pendant_child {S A B:Tree} (e:Emb (.node .leaf S) (.node A B)) : Emb S A ∨ Emb S B := by
  rcases mem_merge.mp ((emb_iff ..).mp e) with h|h|⟨i,im,j,jm,eq⟩
  · exact .inl ((emb_iff ..).mpr (children_mem h).2)
  · exact .inr ((emb_iff ..).mpr (children_mem h).2)
  rcases fork_inj eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr ((emb_iff ..).mpr jm)
  · exact .inl ((emb_iff ..).mpr im)

theorem small_child {q A B} (u:Universal (q+1) (.node A B)) (small:leaves A<q) : Universal q B := by
  intro S size
  have e:=u (.node .leaf S) (by simp only [leaves,size];omega)
  exact (pendant_child e).resolve_left (fun h=>by have:=h.leaves_le;omega)

end UniversalHeight
