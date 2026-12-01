module
public import TreeNet.Defs

@[expose] public section
namespace TreeNet

namespace Network

variable {V E : Type*} (N : Network V E)

lemma step_rank {v w : V} (s : N.Step v w) : N.rank v < N.rank w := by
  obtain ⟨e,rfl,rfl⟩ := s
  exact N.advances e

theorem reach_rank {v w : V} (h : N.Reach v w) : N.rank v ≤ N.rank w := by
  induction h with
  | refl => exact le_rfl
  | tail _ edge prev => exact prev.trans (N.step_rank edge).le

theorem reach_rank_strict {v w : V} (h : N.Reach v w) (distinct : v≠w) : N.rank v < N.rank w := by
  rcases h.cases_head with eq|⟨z,step,rest⟩
  · exact False.elim (distinct eq)
  · exact (N.step_rank step).trans_le (N.reach_rank rest)

theorem strict_vertices (a b : V) : N.Strict (.inl a) (.inl b) ↔ a≠b ∧ N.Reach a b := by
  simp [Strict,start,finish]

theorem strict_vertex_arc (a : V) (e : E) : N.Strict (.inl a) (.inr e) ↔ N.Reach a (N.tail e) := by
  simp [Strict,start,finish]

theorem strict_arc_vertex (e : E) (a : V) : N.Strict (.inr e) (.inl a) ↔ N.Reach (N.head e) a := by
  simp [Strict,start,finish]

theorem strict_arcs (d e : E) : N.Strict (.inr d) (.inr e) ↔ N.Reach (N.head d) (N.tail e) := by
  simp only [Strict,start,finish,ne_eq,Sum.inr.injEq]
  refine ⟨And.right,fun close=>⟨?_,close⟩⟩
  rintro rfl
  exact (N.advances d).not_ge (N.reach_rank close)

def depth : Location V E → ℕ
  | .inl v => 2*N.rank v
  | .inr e => 2*N.rank (N.tail e)+1

theorem rank_strict {p q : Location V E} (h : N.Strict p q) : N.depth p < N.depth q := by
  rcases p with a|d <;> rcases q with b|e
  · obtain ⟨ne,reach⟩ := (N.strict_vertices a b).mp h
    have lt := N.reach_rank_strict reach ne
    simp [depth]; omega
  · have le := N.reach_rank ((N.strict_vertex_arc a e).mp h)
    simp [depth]; omega
  · have le := N.reach_rank ((N.strict_arc_vertex d b).mp h)
    have lt := N.advances d
    simp [depth]; omega
  · have le := N.reach_rank ((N.strict_arcs d e).mp h)
    have lt := N.advances d
    simp [depth]; omega

theorem move (p : Location V E) : N.Reach (N.start p) (N.finish p) := by
  cases p with
  | inl _ => exact .refl
  | inr e => exact .single ⟨e,rfl,rfl⟩

theorem weak_refl (p : Location V E) : N.Weak p p := Or.inl rfl

theorem strict_trans {p q r : Location V E} (x : N.Strict p q) (y : N.Strict q r) :
    N.Strict p r := by
  refine ⟨fun eq=> ((N.rank_strict x).trans (N.rank_strict y)).ne (congrArg N.depth eq),?_⟩
  exact x.2.trans ((N.move q).trans y.2)

theorem strict_weak_trans {p q r : Location V E} (x : N.Strict p q) (y : N.Weak q r) :
    N.Strict p r := by
  rcases y with rfl|y
  · exact x
  · exact N.strict_trans x y

theorem weak_strict_trans {p q r : Location V E} (x : N.Weak p q) (y : N.Strict q r) :
    N.Strict p r := by
  rcases x with rfl|x
  · exact y
  · exact N.strict_trans x y

theorem weak_trans {p q r : Location V E} (x : N.Weak p q) (y : N.Weak q r) :
    N.Weak p r := by
  rcases x with rfl|x
  · exact y
  · exact Or.inr (N.strict_weak_trans x y)

theorem weak_antisymm {p q : Location V E} (x : N.Weak p q) (y : N.Weak q p) : p=q := by
  rcases x with e|x
  · exact e
  rcases y with e|y
  · exact e.symm
  exact False.elim (lt_asymm (N.rank_strict x) (N.rank_strict y))

theorem strict_iff_weak_ne {p q : Location V E} : N.Strict p q ↔ N.Weak p q ∧ p≠q := by
  exact ⟨fun h => ⟨Or.inr h,h.1⟩,fun ⟨h,ne⟩ => h.elim (fun eq => (ne eq).elim) id⟩

theorem strong_outlet (v : V) (p : Location V E) (h : N.Strict (.inl v) p) :
    ∃ u, N.Outlet v u p := by
  have reachable := h.2.trans (N.move p)
  have noLoop : v≠N.finish p := by
    cases p with
    | inl w => exact (N.strict_vertices v w).mp h |>.1
    | inr e =>
      have lt := N.advances e
      have le := N.reach_rank ((N.strict_vertex_arc v e).mp h)
      intro eq
      change v=N.head e at eq
      rw [←eq] at lt
      omega
  exact reachable.cases_head.resolve_left noLoop

theorem route_reach {v w : V} {l : List V} (r : N.Route v l w) : N.Reach v w := by
  induction r with
  | stop => exact .refl
  | next step _ ih => exact (Relation.ReflTransGen.single step).trans ih

theorem reach_route {v w : V} (r : N.Reach v w) : ∃ l, N.Route v l w := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.stop _⟩
  | head edge _ ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨_,.next edge h⟩

theorem route_suffix {v w u : V} {l : List V} (r : N.Route v l w) (mem : u∈l) :
    N.Reach v u ∧ N.Reach u w := by
  induction r with
  | stop => simp at mem
  | @next v z w l step r ih =>
    have rz : N.Reach v z := .single step
    rcases List.mem_cons.mp mem with rfl|rest
    · exact ⟨rz,N.route_reach r⟩
    · obtain ⟨left,right⟩ := ih rest
      exact ⟨rz.trans left,right⟩

theorem route_nodup {v w : V} {l : List V} (r : N.Route v l w) : (v::l).Nodup := by
  induction r with
  | stop => simp
  | @next v z w l step r ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro mem
    rcases List.mem_cons.mp mem with eq|rest
    · exact (N.step_rank step).ne (congrArg N.rank eq)
    · have h := (N.route_suffix r rest).1
      exact (N.step_rank step).not_ge (N.reach_rank h)

/-- A route containing a child can be shortened to a route that starts
with that child. This justifies the first-outlet criterion even with shortcuts. -/
theorem outlet_iff_route {v u : V} {p : Location V E} :
    N.Outlet v u p ↔ N.Step v u ∧ ∃ l, N.Route v l (N.finish p) ∧ u∈l := by
  constructor
  · rintro ⟨arc,reach⟩
    obtain ⟨l,route⟩ := N.reach_route reach
    exact ⟨arc,u::l,.next arc route,by simp⟩
  · rintro ⟨arc,l,route,mem⟩
    exact ⟨arc,(N.route_suffix route mem).2⟩

theorem separated_iff_outlets {v : V} {p q : Location V E} :
    (∃ u w l₁ l₂, u≠w ∧ N.Step v u ∧ N.Step v w ∧
      N.Route v l₁ (N.finish p) ∧ N.Route v l₂ (N.finish q) ∧ u∈l₁ ∧ w∈l₂) ↔
    ∃ u w, u≠w ∧ N.Outlet v u p ∧ N.Outlet v w q := by
  constructor
  · rintro ⟨u,w,a,b,ne,s,t,ra,rb,ma,mb⟩
    exact ⟨u,w,ne,(N.outlet_iff_route).mpr ⟨s,a,ra,ma⟩,(N.outlet_iff_route).mpr ⟨t,b,rb,mb⟩⟩
  · rintro ⟨u,w,ne,s,t⟩
    obtain ⟨su,a,ar,am⟩ := (N.outlet_iff_route).mp s
    obtain ⟨sw,b,br,bm⟩ := (N.outlet_iff_route).mp t
    exact ⟨u,w,a,b,ne,su,sw,ar,br,am,bm⟩

end Network
end TreeNet
