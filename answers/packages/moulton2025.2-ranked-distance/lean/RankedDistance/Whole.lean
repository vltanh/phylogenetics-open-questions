module
public import RankedDistance.Route
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {k : ℕ} {d : Tally n}

def endsFixed (d : Tally n) := ∀ i, i.val = 0 ∨ i.val+1 = n → d i = 0

theorem Walk.route (p : Walk valid X k Y) :
    ∃ d, Route univ X d Y ∧ endsFixed d ∧ (∑ i, d i) = k := by
  induction p with
  | nil v =>
    exact ⟨0,.nil (fun i _ j _ => v.2.2 i j) (fun _ _ => rfl),fun _ _ => rfl,by simp⟩
  | @snoc l V Z q u h ih =>
    obtain ⟨d,r,t,g⟩ := ih
    obtain ⟨a,j,m⟩ := (hamming_one V Z).mp h
    refine ⟨_,r.snoc (a := a) ⟨mem_univ _,j,fun i _ => m i⟩ (fun i _ j _ => u.2.2 i j),?_,?_⟩
    · intro i e
      have ne : i ≠ a := by
        intro eq
        subst i
        rcases e with e|e
        · exact j ((q.last.1 a e).trans (u.1 a e).symm)
        exact j ((q.last.2.1 a e).trans (u.2.1 a e).symm)
      simp [t i e,unitAt,ne]
    rw [tally_succ d (mem_univ a),g]

theorem Route.whole (r : Route univ X d Y) (v : valid X) (t : endsFixed d) :
    Walk valid X (∑ i, d i) Y := by
  induction r with
  | @nil Y _ h =>
    have : X = Y := funext fun i => h i (mem_univ _)
    subst Y
    simpa using Walk.nil v
  | @snoc d Y Z a p m u ih =>
    have e (i : Fin n) (h : i.val = 0 ∨ i.val+1 = n) : X i = Z i :=
      (p.snoc m u).zero (mem_univ _) (t i h)
    have w : valid Z := by
      refine ⟨fun i h => (e i (.inl h)).symm.trans (v.1 i h),
        fun i h => (e i (.inr h)).symm.trans (v.2.1 i h),fun i j => u i (mem_univ _) j (mem_univ _)⟩
    rw [tally_succ d (mem_univ a)]
    have g : endsFixed d := fun i h => (Nat.add_eq_zero_iff.mp (show d i + unitAt a i = 0 from t i h)).1
    exact .snoc (ih g) w ((hamming_one Y Z).mpr ⟨a,m.2.1,fun i => m.2.2 i (mem_univ _)⟩)

theorem Walk.lower (p : Walk valid X k Y) : hamming X Y ≤ k := by
  obtain ⟨_,r,_,g⟩ := p.route
  rw [← total_mismatch,← g]
  exact sum_le_sum fun _ i => r.minimum i

theorem Route.endpoints (r : Route univ X d Y) (v : valid X) (w : valid Y)
    (l : ∀ i, i.val = 0 ∨ i.val+1 = n → d i ≤ 1) : endsFixed d := by
  intro i e
  have m : X i = Y i := by
    rcases e with h|h
    · exact (v.1 i h).trans (w.1 i h).symm
    exact (v.2.1 i h).trans (w.2.1 i h).symm
  rw [← r.tight (mem_univ i) (l i e)]
  simp [mismatch,m]

end RankedDistance
