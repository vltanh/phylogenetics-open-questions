module
public import SPRScoring.Defs
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

variable {P B : Type} {H : SimpleGraph P} {G : SimpleGraph B}
variable {s x y : P} {u v j k : B}

def hit (u v j k : B) := j = u ∧ k = v ∨ j = v ∧ k = u

def apart (G : SimpleGraph B) (u v j k : B) :=
  ¬ (G.deleteEdges {s(u,v)}).Reachable j k

theorem unchanged (u v : B) (a : G.Adj j k) (h : ¬ hit u v j k) :
    (G.deleteEdges {s(u,v)}).Adj j k :=
  deleteEdges_adj.mpr ⟨a,by simpa [Sym2.eq_iff,hit] using h⟩

def through (G : SimpleGraph B) (u v j k : B) :=
  G.dist j u + 1 + G.dist v k = G.dist j k

theorem cross_iff :
    crosses G u v j k = true ↔ through G u v j k ∨ through G v u j k := by
  simp [crosses,through]

theorem avoid_walk (g : G.Connected) (he : G.Adj u v)
    {A : Type} (K : SimpleGraph A) (f : B → A)
    (keep : ∀ {a b}, G.Adj a b → ¬hit u v a b → K.Adj (f a) (f b))
    (w : G.Walk j k) (d : w.length = G.dist j k) (e : ¬ crosses G u v j k) :
    ∃ z : K.Walk (f j) (f k), z.length = w.length := by
  induction w with
  | nil => exact ⟨.nil,rfl⟩
  | @cons x y z a w ih =>
    rw [Walk.length_cons] at d
    have ab : G.dist x y = 1 := dist_eq_one_iff_adj.mpr a
    have tri (i j k : B) : G.dist i k ≤ G.dist i j + G.dist j k := g.dist_triangle
    have rest : w.length = G.dist y z := by have := dist_le w; have := tri x y z;omega
    have nh : ¬hit u v x y := by
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> apply e <;> rw [cross_iff]
      · left;unfold through;rw [dist_self];omega
      · right;unfold through;rw [dist_self];omega
    have nc : ¬crosses G u v y z := by
      rw [cross_iff] at e ⊢
      have l := tri x y u
      have m := tri x y v
      have r := tri x u z
      have t := tri x v z
      have i := tri v u z
      have j := tri u v z
      rw [dist_eq_one_iff_adj.mpr he.symm] at i
      rw [dist_eq_one_iff_adj.mpr he] at j
      unfold through at *
      omega
    obtain ⟨b,eq⟩ := ih rest nc
    exact ⟨.cons (keep a nh) b,by simp [eq]⟩

theorem avoids (g : G.Connected) (he : G.Adj u v) (e : ¬crosses G u v j k) :
    (G.deleteEdges {s(u,v)}).Reachable j k := by
  obtain ⟨w,d⟩ := g.exists_walk_length_eq_dist j k
  obtain ⟨p,_⟩ := avoid_walk g he _ id (unchanged u v) w d e
  exact ⟨p⟩

theorem first_side (g : G.Connected) (he : G.Adj u v) (l : G.dist j u ≤ G.dist j v) :
    (G.deleteEdges {s(u,v)}).Reachable j u := by
  apply avoids g he
  rw [cross_iff]
  unfold through
  omega

theorem split_iff (g : G.IsTree) (he : G.Adj u v) :
    apart G u v j k ↔ crosses G u v j k := by
  constructor
  · exact fun h => by_contra fun n => h (avoids g.connected he n)
  have obstruction {a b : B} (ab : G.Adj a b) (h : through G a b j k) :
      apart G a b j k := by
    intro r
    have c := g.connected
    have p : G.dist j k ≤ G.dist j b + G.dist b k := c.dist_triangle
    have q : G.dist j k ≤ G.dist j a + G.dist a k := c.dist_triangle
    unfold through at h
    have x := first_side c ab (j := j) (by omega)
    have y := first_side c ab.symm (j := k) (by
      rw [dist_comm (u := k),dist_comm (u := k)];omega)
    rw [Sym2.eq_swap] at y
    exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp g.isAcyclic ab))
      ((x.symm.trans r).trans y)
  rw [cross_iff]
  rintro (h|h)
  · exact obstruction he h
  unfold apart
  rw [Sym2.eq_swap]
  exact obstruction he.symm h

end SPRScoring
