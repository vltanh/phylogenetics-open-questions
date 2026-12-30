module

public import RobustOrientations.Shape
public import RobustOrientations.Alternative
public import RobustOrientations.Padding

public section

namespace RobustOrientations

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)

theorem cubic_bijection (s t : V) (n r : ℕ) (h : G.Simple)
    (cubic : ∀ v, G.degree v = 3) (hr : r < n+1) :
    Set.BijOn (fun a : E → Bool => lift a n)
      {a | ST G a s t ∧ Nontransitive G a}
      {b | ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
        ExactlyRobust (subdivide G n) b (n+1+r)} := by
  have iff (a : E → Bool) :
      (ST (subdivide G n) (lift a n) (Sum.inl s) (Sum.inl t) ∧
        ExactlyRobust (subdivide G n) (lift a n) (n+1+r)) ↔
      ST G a s t ∧ Nontransitive G a := by
    have hx := exact_dense G a n 1 r hr (cubic_surplus G h cubic s)
    rw [mul_one] at hx
    rw [st_lift_iff,hx,robust_one_iff]
    exact ⟨fun ⟨hst,_,hn⟩ => ⟨hst,hn⟩,fun ⟨hst,hn⟩ => ⟨hst,hst.2,hn⟩⟩
  refine ⟨fun a ha => (iff a).mpr ha,?_,?_⟩
  · intro a _ b _ heq
    funext e
    exact congrFun heq (e,0)
  · intro b hb
    obtain ⟨a,rfl⟩ := bipolar_coherent G n hb.1.1
    exact ⟨a,(iff a).mp hb,rfl⟩

theorem cubic_reduction (s t : V) (n r : ℕ) (h : G.Simple)
    (cubic : ∀ v, G.degree v = 3) (hr : r < n+1) :
    (∃ b : SubEdge E n → Bool, ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
        ExactlyRobust (subdivide G n) b (n+1+r)) ↔
    ∃ a : E → Bool, ST G a s t ∧ Nontransitive G a := by
  simpa using (exists_exact_dense G s t n 1 r hr (cubic_surplus G h cubic s)).trans
    (exists_nontransitive G s t)

theorem even_reduction (s t : V) (q n : ℕ) (hq : 2 ≤ q) (hn : n+1 = 2*(q/2))
    (h : G.Simple) (cubic : ∀ v, G.degree v = 3) :
    (subdivide G n).Simple ∧ (subdivide G n).Bipartite ∧
    (∀ v, (subdivide G n).degree v ≤ 3) ∧
    ((∃ b : SubEdge E n → Bool, ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
        ExactlyRobust (subdivide G n) b q) ↔
      ∃ a : E → Bool, ST G a s t ∧ Nontransitive G a) := by
  refine ⟨subdivide_simple G n h, even_bipartite G n (by omega), ?_, ?_⟩
  · rintro (v | ⟨e,j⟩)
    · rw [degree_old G n h, cubic]
    · rw [degree_new]
      decide
  · have eq : n+1+(q-(n+1)) = q := by omega
    have step := cubic_reduction G s t n (q-(n+1)) h cubic (by omega)
    rwa [eq] at step

end RobustOrientations
