module
public import NetworkRankings

@[expose] public noncomputable section
namespace NetworkRankings

variable {P J : Type*} [Fintype P] [Fintype J]
abbrev LastRank (P J : Type*) [Fintype P] [Fintype J] := Fin (Fintype.card (Symbol P J))

def clock {m : ℕ} : Option (Fin m) → ℕ
  | none => 0
  | some k => k.val+1

structure IncidenceOrder (G : Ends P J) where
  place : Symbol P J ≃ LastRank P J
  respects : ∀ a b, incidenceArc G a b → place a < place b

/-- A ranking bijects the connected reticulation events with all available
ranks, starts at zero and respects the strict precedence of tree arcs. -/
structure Ranking (G : Ends P J) where
  place : Event P J ≃ Option (LastRank P J)
  first : place none=none
  respects : ∀ a b, eventArc G a b → clock (place a) < clock (place b)

@[ext] theorem Ranking.ext {G : Ends P J} {r s : Ranking G} (h : r.place=s.place) : r=s := by
  cases r; cases s; congr

@[ext] theorem IncidenceOrder.ext {G : Ends P J} {r s : IncidenceOrder G} (h : r.place=s.place) :
    r=s := by cases r; cases s; congr

def lift (G : Ends P J) (s : IncidenceOrder G) : Ranking G where
  place := s.place.optionCongr
  first := rfl
  respects := by
    intro a b ab
    rcases (event_arc_iff G a b).mp ab with ⟨rfl,u,rfl⟩|⟨x,y,rfl,rfl,inc⟩
    · simp [clock]
    · simpa [clock] using s.respects x y inc

theorem remove_apply {G : Ends P J} (r : Ranking G) (x : Symbol P J) :
    some (r.place.removeNone x)=r.place (some x) := by
  apply Equiv.removeNone_some
  cases eq : r.place (some x) with
  | some j => exact ⟨_,rfl⟩
  | none => exact (Option.some_ne_none _ (r.place.injective (eq.trans r.first.symm))).elim

def unlift (G : Ends P J) (r : Ranking G) : IncidenceOrder G where
  place := r.place.removeNone
  respects := by
    intro x y xy
    have h := r.respects _ _ ((event_arc_iff _ _ _).mpr (Or.inr ⟨_,_,rfl,rfl,xy⟩))
    rw [←remove_apply,←remove_apply] at h
    simpa [clock] using h

/-- The reduction is parsimonious for each finite input, including isolated
vertices, empty graphs and arbitrary choices of endpoint order. -/
def rankingEquiv (G : Ends P J) : IncidenceOrder G ≃ Ranking G where
  toFun := lift G
  invFun := unlift G
  left_inv s := IncidenceOrder.ext (Equiv.removeNone_optionCongr _)
  right_inv r := by
    apply Ranking.ext
    apply Equiv.ext; intro x
    cases x with
    | none => exact r.first.symm
    | some x => exact remove_apply r x

theorem count_equal (G : Ends P J) : Nat.card (Ranking G)=Nat.card (IncidenceOrder G) :=
  (Nat.card_congr (rankingEquiv G)).symm

/-- Direct definition on all internal network vertices. It uses the generated
reticulation equivalence relation, rather than naming any event component. -/
structure VertexRanking (G : Ends P J) where
  rank : Core P J → Option (LastRank P J)
  root_zero : rank .root=none
  onto : Function.Surjective rank
  ties : ∀ u v, rank u=rank v ↔ Relation.EqvGen (retArc G) u v
  tree_arc : ∀ u v, coreArc G u v → ¬isHybrid v → clock (rank u)<clock (rank v)

@[ext] theorem VertexRanking.ext {G : Ends P J} {r s : VertexRanking G} (h : r.rank=s.rank) :
    r=s := by cases r; cases s; congr

def onVertices (G : Ends P J) (r : Ranking G) : VertexRanking G where
  rank u := r.place (event u)
  root_zero := r.first
  onto j := by obtain ⟨z,rfl⟩ := r.place.surjective j; exact ⟨repr z,by simp⟩
  ties u v := by rw [Equiv.apply_eq_iff_eq,event_fibre]
  tree_arc u v hu ht := r.respects _ _ ⟨u,v,hu,ht,rfl,rfl⟩

theorem canonical_rank {G : Ends P J} (r : VertexRanking G) (u : Core P J) :
    r.rank (repr (event u))=r.rank u := (r.ties _ _).mpr ((event_fibre _ _ _).mpr (event_repr _))

def onEvents (G : Ends P J) (r : VertexRanking G) : Ranking G where
  place := Equiv.ofBijective (fun z => r.rank (repr z)) ⟨by
    intro a b h
    have eq := (event_fibre G _ _).mp ((r.ties _ _).mp h)
    simpa using eq,by
    intro j
    obtain ⟨u,rfl⟩ := r.onto j
    exact ⟨event u, canonical_rank r u⟩⟩
  first := r.root_zero
  respects := by
    rintro a b ⟨u,v,hu,ht,rfl,rfl⟩
    change clock (r.rank (repr (event u))) < clock (r.rank (repr (event v)))
    rw [canonical_rank,canonical_rank]
    exact r.tree_arc u v hu ht

def vertexEquiv (G : Ends P J) : Ranking G ≃ VertexRanking G where
  toFun := onVertices G
  invFun := onEvents G
  left_inv r := by apply Ranking.ext; apply Equiv.ext; intro z; change r.place (event (repr z))=_; simp
  right_inv r := by apply VertexRanking.ext; funext u; exact canonical_rank r u

theorem vertex_count_equal (G : Ends P J) :
    Nat.card (VertexRanking G)=Nat.card (IncidenceOrder G) :=
  (Nat.card_congr ((rankingEquiv G).trans (vertexEquiv G))).symm

end NetworkRankings
