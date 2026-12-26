module
public import SPRScoring.Lift
@[expose] public noncomputable section
namespace SPRScoring
open scoped Classical
open Finset SimpleGraph

variable {P B : Type} {H : SimpleGraph P} {G : SimpleGraph B}
variable {s x y : P} {u v j k : B}

def smooth {A : Type} (K : SimpleGraph A) (f : A → ℕ) :=
  ∀ ⦃x y⦄, K.Adj x y → f y ≤ f x + 1

theorem exact_dist {A : Type} {K : SimpleGraph A} {x y : A} {f : A → ℕ}
    (lip : smooth K f) (z : f x = 0) {d : ℕ} (fd : f y = d)
    (walk : ∃ w : K.Walk x y, w.length = d) : K.dist x y = d := by
  have lower {a b : A} (p : K.Walk a b) : f b ≤ f a+p.length := by
    induction p with
    | nil => simp
    | cons e p ih => rw [Walk.length_cons];have := lip e;omega
  obtain ⟨w,l⟩ := walk
  obtain ⟨p,d'⟩ := Reachable.exists_walk_length_eq_dist (show K.Reachable x y from ⟨w⟩)
  have := lower p
  have := dist_le w
  omega

def height (l : P → ℕ) (r : B → ℕ) (c : ℕ) : Vertex P B → ℕ
  | .inl i => l i
  | .inr none => c
  | .inr (some i) => r i

theorem glue {l : P → ℕ} {r : B → ℕ} {c : ℕ}
    (pl : smooth H l) (pr : ∀ ⦃j k⦄, G.Adj j k → ¬hit u v j k → r k ≤ r j + 1)
    (a : l s ≤ c+1 ∧ c ≤ l s+1) (b : r u ≤ c+1 ∧ c ≤ r u+1)
    (d : r v ≤ c+1 ∧ c ≤ r v+1) :
    smooth (graft H G s u v) (height l r c) := by
  rintro (i|(_|j)) (k|(_|w)) e
  · exact pl (left_adj.mp e)
  · simp [graft,fromRel_adj] at e
    subst i;exact a.2
  · simp [graft,fromRel_adj] at e
  · simp [graft,fromRel_adj] at e
    subst k;exact a.1
  · exact (e.ne rfl).elim
  · simp [graft,fromRel_adj] at e
    rcases e with rfl|rfl
    · exact b.1
    exact d.1
  · simp [graft,fromRel_adj] at e
  · simp [graft,fromRel_adj] at e
    rcases e with rfl|rfl
    · exact b.2
    exact d.2
  · obtain ⟨m,n⟩ := right_adj.mp e
    exact pr m n

theorem basic_height (H : SimpleGraph P) (x : P) : smooth H (H.dist x) := by
  intro i j e
  have := e.diff_dist_adj (u := x)
  omega

def adjusted (G : SimpleGraph B) (u v j k : B) :=
  G.dist j k + (if crosses G u v j k then 1 else 0)

theorem right_height (g : G.IsTree) (he : G.Adj u v) (j : B) :
    ∀ ⦃i k⦄, G.Adj i k → ¬hit u v i k →
      adjusted G u v j k ≤ adjusted G u v j i + 1 := by
  intro i k e d
  have a := (unchanged u v e d).reachable
  have t : apart G u v j k ↔ apart G u v j i :=
    not_congr ⟨fun h => h.trans a.symm,fun h => h.trans a⟩
  rw [split_iff g he,split_iff g he] at t
  unfold adjusted
  rw [if_congr t rfl rfl]
  have := basic_height G j e
  omega

theorem tip_height (g : G.IsTree) (he : G.Adj u v) (j : B) :
    adjusted G u v j u ≤ hdist G u v j+1 ∧ hdist G u v j ≤ adjusted G u v j u+1 := by
  unfold adjusted hdist
  rw [dist_comm (u := u) (v := j),dist_comm (u := v) (v := j)]
  have := g.dist_eq_dist_add_one_of_adj j he
  split <;> omega

theorem right_potential (h : H.Connected) (g : G.IsTree) (he : G.Adj u v)
    (s : P) (j : B) : smooth (graft H G s u v)
    (height (fun x => H.dist s x + 1 + hdist G u v j) (adjusted G u v j)
      (hdist G u v j)) := by
  refine glue ?_ (right_height g he j) ?_ (tip_height g he j) ?_
  · intro i k e
    dsimp only
    have := h.dist_triangle (u := s) (v := i) (w := k)
    rw [dist_eq_one_iff_adj.mpr e] at this
    omega
  · simp;omega
  have t := tip_height g he.symm j
  have eq : crosses G v u j v = crosses G u v j v := by simp [crosses,Bool.or_comm]
  simpa only [adjusted,hdist,eq,min_comm] using t

theorem left_potential (H : SimpleGraph P) (G : SimpleGraph B) (s x : P) (u v : B) :
    smooth (graft H G s u v)
      (height (H.dist x) (fun _ => H.dist x s) (H.dist x s)) :=
  glue (basic_height H x) (by intros;omega) (by omega) (by omega) (by omega)

end SPRScoring
