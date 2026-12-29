module

public import ConstrainedSearch.Influence

@[expose] public section

namespace ConstrainedSearch

open Relation
variable {V H : Type}

lemma row_congr (r : Row H V) (x y : Choice H)
    (e : ∀ i, r.key = some i → x i = y i) : r.val x = r.val y := by
  unfold Row.val
  cases h : r.key with
  | none => rfl
  | some i => simp only [e i h]

lemma read_child (N : Network V H) (T : V → Row H V) (x y : Choice H) (v w : V)
    (same : ∀ h, N.reads T v h → x h = y h) (e : N.arc x v w) :
    N.arc y v w ∧ (T w).val x = (T w).val y := by
  rcases e with e | ⟨h,rfl,rfl⟩
  · exact ⟨.inl e,row_congr _ x y fun _ a => same _ (.inr (.inr ⟨w,.inl e,a⟩))⟩
  have a : x h = y h := same h (.inr (.inl ⟨x h,rfl⟩))
  exact ⟨.inr ⟨h,congrArg (N.parent h) a,rfl⟩,
    row_congr _ x y fun _ d => same _ (.inr (.inr ⟨_,.inr ⟨h,x h,rfl,rfl⟩,d⟩))⟩

lemma read_step (N : Network V H) (T : V → Row H V) (x y : Choice H) (v z : V)
    (same : ∀ h, N.reads T v h → x h = y h) (g : N.step T x v z) : N.step T y v z := by
  rcases g with e | ⟨w,e,r⟩
  · exact .inl e
  obtain ⟨f,a⟩ := read_child N T x y v w same e
  exact .inr ⟨w,f,a ▸ r⟩

/-- `lem:rows` Local checks extend to all switchings. -/
theorem local_step (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (v z : V) : z ∈ (T v).val x ↔ N.step T x v z := by
  classical
  let y : Choice H := fun h => if N.reads T v h then x h else false
  have same : ∀ h, N.reads T v h → x h = y h := by
    intro h r
    simp [y,r]
  rw [row_congr (T v) x y (fun i e => same i (.inl e)),
    ok v y (fun h a => by simp [y,a])]
  exact ⟨read_step N T y x v z (fun h r => (same h r).symm),read_step N T x y v z same⟩

/-- `lem:rows` Certified rows are exactly reachability sets. -/
theorem sound (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (v z : V) : z ∈ (T v).val x ↔ N.below x v z := by
  induction v using WellFounded.induction (measure N.rank).wf with
  | h v ih =>
    rw [local_step N T ok]
    constructor
    · rintro (rfl|⟨w,e,b⟩)
      · exact .refl
      exact .head e ((ih w (arc_rank N x e)).mp b)
    · intro p
      rcases ReflTransGen.cases_head p with rfl|⟨w,e,g⟩
      · exact .inl rfl
      exact .inr ⟨w,e,(ih w (arc_rank N x e)).mpr g⟩

/-- `lem:rows` Locality guarantees the existence of a certified table. -/
theorem complete [Fintype H] [DecidableEq H] (N : Network V H) (locality : N.locality) :
    ∃ i : V → Option H, N.checked (fun v => N.sample v (i v)) := by
  classical
  have keys (v : V) : ∃ i : Option H, ∀ h, N.side v h → i = some h := by
    by_cases e : ∃ h, N.side v h
    · obtain ⟨j,b⟩ := e
      exact ⟨some j,fun h a => congrArg some (locality v j h b a)⟩
    exact ⟨none,fun h a => (e ⟨h,a⟩).elim⟩
  choose i cover using keys
  refine ⟨i,?_⟩
  intro v x _ z
  rw [sampled N v _ (cover v)]
  constructor
  · intro p
    rcases ReflTransGen.cases_head p with rfl|⟨w,e,g⟩
    · exact .inl rfl
    exact .inr ⟨w,e,(sampled N w _ (cover w) x z).mpr g⟩
  · rintro (rfl|⟨w,e,b⟩)
    · exact .refl
    exact .head e ((sampled N w _ (cover w) x z).mp b)

lemma ancestors (N : Network V H) (one : N.unique) (x : Choice H) {u v z : V}
    (p : N.below x u z) (q : N.below x v z) : N.below x u v ∨ N.below x v u := by
  induction p with
  | refl => exact .inr q
  | @tail a b p e ih =>
    rcases ReflTransGen.cases_tail q with rfl|⟨c,r,g⟩
    · exact .inl (p.tail e)
    have : c = a := one x _ _ _ g e
    subst c
    exact ih r

/-- `lem:rows` Intersecting descendant sets are nested. -/
theorem laminar (N : Network V H) (one : N.unique) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (u v : V) : ¬crosses ((T u).val x) ((T v).val x) := by
  rintro ⟨a,b,c,ha,na,hb,nb,hk,hl⟩
  simp only [sound N T ok] at ha na hb nb hk hl
  rcases ancestors N one x hk hl with h|h
  · exact nb (h.trans hb)
  · exact na (h.trans ha)

end ConstrainedSearch
