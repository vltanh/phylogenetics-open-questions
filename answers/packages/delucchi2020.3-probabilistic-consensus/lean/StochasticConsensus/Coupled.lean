import StochasticConsensus.FiniteLaw

namespace StochasticConsensus
open scoped BigOperators
noncomputable section

variable {S : Type*} [Fintype S] [LinearOrder S]

/-- The auxiliary order is transported by a single, persistent random permutation. -/
def priorityOp (e : Equiv.Perm S) (x y : S) : S := e.symm (min (e x) (e y))

theorem priorityOp_comm (e : Equiv.Perm S) (x y : S) :
    priorityOp e x y = priorityOp e y x := by simp [priorityOp, min_comm]

theorem priorityOp_idem (e : Equiv.Perm S) (x : S) : priorityOp e x x = x := by
  simp [priorityOp]

theorem priorityOp_assoc (e : Equiv.Perm S) (x y z : S) :
    priorityOp e (priorityOp e x y) z = priorityOp e x (priorityOp e y z) := by
  simp [priorityOp, min_assoc]

theorem priorityOp_conservative (e : Equiv.Perm S) (x y : S) :
    priorityOp e x y = x ∨ priorityOp e x y = y := by
  by_cases h : e x ≤ e y
  · left; simp [priorityOp, min_eq_left h]
  · right; simp [priorityOp, min_eq_right (le_of_not_ge h)]

/-- A nonempty profile is represented by its set of distinct input states. -/
def priorityChoice (e : Equiv.Perm S) (P : Finset S) (hP : P.Nonempty) : S :=
  e.symm ((P.image e).min' (hP.image e))

theorem priorityChoice_mem (e : Equiv.Perm S) (P : Finset S) (hP : P.Nonempty) :
    priorityChoice e P hP ∈ P := by
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.min'_mem (P.image e) (hP.image e))
  unfold priorityChoice
  rw [← he, Equiv.symm_apply_apply]
  exact hx

theorem priorityChoice_le (e : Equiv.Perm S) (P : Finset S) (hP : P.Nonempty)
    {x : S} (hx : x ∈ P) : e (priorityChoice e P hP) ≤ e x := by
  unfold priorityChoice
  rw [Equiv.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

theorem priorityChoice_unique (e : Equiv.Perm S) (P : Finset S) (hP : P.Nonempty)
    (x : S) (hx : x ∈ P) (hle : ∀ y ∈ P, e x ≤ e y) :
    priorityChoice e P hP = x := by
  apply e.injective
  exact le_antisymm (priorityChoice_le e P hP hx)
    (hle _ (priorityChoice_mem e P hP))

@[simp] theorem priorityChoice_singleton (e : Equiv.Perm S) (x : S) :
    priorityChoice e {x} (Finset.singleton_nonempty x) = x := by
  simp [priorityChoice]

/-- All binary merge trees give the same output with the same random seed. -/
theorem priorityChoice_union (e : Equiv.Perm S) (P Q : Finset S)
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    priorityChoice e (P ∪ Q) (hP.mono Finset.subset_union_left) =
      priorityOp e (priorityChoice e P hP) (priorityChoice e Q hQ) := by
  apply priorityChoice_unique
  · rcases priorityOp_conservative e (priorityChoice e P hP) (priorityChoice e Q hQ)
      with h | h
    · rw [h]
      exact Finset.mem_union_left _ (priorityChoice_mem e P hP)
    · rw [h]
      exact Finset.mem_union_right _ (priorityChoice_mem e Q hQ)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · calc
        e (priorityOp e (priorityChoice e P hP) (priorityChoice e Q hQ)) =
            min (e (priorityChoice e P hP)) (e (priorityChoice e Q hQ)) := by
              simp [priorityOp]
        _ ≤ e (priorityChoice e P hP) := min_le_left _ _
        _ ≤ e x := priorityChoice_le e P hP hx
    · calc
        e (priorityOp e (priorityChoice e P hP) (priorityChoice e Q hQ)) =
            min (e (priorityChoice e P hP)) (e (priorityChoice e Q hQ)) := by
              simp [priorityOp]
        _ ≤ e (priorityChoice e Q hQ) := min_le_right _ _
        _ ≤ e x := priorityChoice_le e Q hQ hx

/-- Relabeling is absorbed by a bijection of the finite seed space. -/
def prioritySeedChange (g : Equiv.Perm S) : Equiv.Perm (Equiv.Perm S) where
  toFun e := g.symm.trans e
  invFun e := g.trans e
  left_inv e := by ext x; simp
  right_inv e := by ext x; simp

theorem priorityChoice_equivariant (g e : Equiv.Perm S)
    (P : Finset S) (hP : P.Nonempty) :
    priorityChoice (prioritySeedChange g e) (P.image g) (hP.image g) =
      g (priorityChoice e P hP) := by
  apply priorityChoice_unique
  · exact Finset.mem_image.mpr ⟨priorityChoice e P hP, priorityChoice_mem e P hP, rfl⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa [prioritySeedChange] using priorityChoice_le e P hP hx

def priorityLaw (P : Finset S) (hP : P.Nonempty) : Law S :=
  (Law.uniform (Equiv.Perm S)).map (fun e => priorityChoice e P hP)

theorem priorityLaw_unanimous (x : S) :
    (priorityLaw {x} (Finset.singleton_nonempty x)).mass = point x := by
  simpa only [priorityLaw, priorityChoice_singleton] using
    (Law.uniform (Equiv.Perm S)).map_const_mass x

/-- Every unanimous predicate holds with probability one, not only tree triples. -/
theorem priorityLaw_pareto (P : Finset S) (hP : P.Nonempty) (A : S → Prop)
    (hA : ∀ x ∈ P, A x) : (priorityLaw P hP).event A = 1 := by
  rw [priorityLaw, Law.event_map]
  apply Law.event_eq_one_of_forall
  intro e
  exact hA _ (priorityChoice_mem e P hP)

/-- Neutrality holds in distribution, even though a fixed seed need not be neutral. -/
theorem priorityLaw_neutral (g : Equiv.Perm S) (P : Finset S) (hP : P.Nonempty) :
    priorityLaw (P.image g) (hP.image g) = (priorityLaw P hP).map g := by
  unfold priorityLaw
  calc
    (Law.uniform (Equiv.Perm S)).map (fun e => priorityChoice e (P.image g) (hP.image g)) =
        (Law.uniform (Equiv.Perm S)).map
          ((fun e => priorityChoice e (P.image g) (hP.image g)) ∘ prioritySeedChange g) :=
      (Law.uniform_reindex _ (prioritySeedChange g)).symm
    _ = (Law.uniform (Equiv.Perm S)).map (fun e => g (priorityChoice e P hP)) := by
      congr 1
      funext e
      exact priorityChoice_equivariant g e P hP
    _ = ((Law.uniform (Equiv.Perm S)).map (fun e => priorityChoice e P hP)).map g :=
      (Law.map_map _ _ _).symm

/-- Repeating an input cannot change a persistent idempotent fold. -/
theorem shared_fold_repeat (m : S → S → S) (hi : ∀ x, m x x = x) (x y : S) :
    m (m x x) y = m x y := by rw [hi x]

end
end StochasticConsensus
