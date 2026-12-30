module

public import DistanceMoments.Recover

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H K : Type} {u : H → Metric X} {v : K → Metric X}
    {Z : Switch H → Metric X} {W : Switch K → Metric X} {p : H → ℝ} {q : K → ℝ}
    {x y z : ℝ} {a b c : Metric X}
open scoped Classical


def Match (x : ℝ) (a : Metric X) (y : ℝ) (b : Metric X) :=
  (x = y ∧ a = b) ∨ (x = 1 - y ∧ a = -b)

lemma Match.symm (m : Match x a y b) : Match y b x a := by
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  exact Or.inr ⟨by ring,(neg_neg _).symm⟩

lemma Match.trans (m : Match x a y b) (n : Match y b z c) : Match x a z c := by
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n
  rcases n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨by ring,neg_neg _⟩

lemma Recovered.matching {m : ContrastMoments X} (r : Recovered m x a) (t : Recovered m y b) :
    Match x a y b :=
  Match.trans (Match.symm (show Match m.prob m.vec x a from r)) t

lemma Match.index {i j : H} (m : Match x (u i) y (u j))
    (h : ∀ i, ∃ Q, Isolates Q u i) : i = j := by
  by_contra v
  obtain ⟨Q,w,t⟩ := h i
  have l := t j (Ne.symm v)
  rcases m with ⟨_,a⟩|⟨_,a⟩
  · exact w (a.symm ▸ l)
  rw [a] at w
  simp only [Quartet.eval,Pi.neg_apply] at w l
  exact w (by linarith)

lemma reindex_match (hu : ∀ i, ∃ Q, Isolates Q u i) (hv : ∀ i, ∃ Q, Isolates Q v i)
    (h : ∀ i, ∃ j, Match (p i) (u i) (q j) (v j))
    (k : ∀ j, ∃ i, Match (q j) (v j) (p i) (u i)) :
    ∃ e : H ≃ K, ∀ i, Match (p i) (u i) (q (e i)) (v (e i)) := by
  choose f a using h
  choose g b using k
  have l (i : H) : g (f i) = i := ((a i).trans (b _)).index hu |>.symm
  have r (j : K) : f (g j) = j := ((b j).trans (a _)).index hv |>.symm
  exact ⟨⟨f,g,l,r⟩,a⟩

lemma coordinates (e : H ≃ K)
    (w : ∀ i, Match (p i) (u i) (q (e i)) (v (e i))) :
    ∃ t : Switch H ≃ Switch K, ∀ s i,
      ((if s i then p i else 1 - p i) =
        if t s (e i) then q (e i) else 1 - q (e i)) ∧
      ∀ xy, noise p i s * u i xy = noise q (e i) (t s) * v (e i) xy := by
  let f (i : H) (b : Bool) :=
    if p i = q (e i) ∧ u i = v (e i) then b else !b
  have a (i : H) (b : Bool) : f i (f i b) = b := by unfold f;split <;> simp
  let t : Switch H ≃ Switch K :=
    ⟨fun s j => f (e.symm j) (s (e.symm j)),fun s i => f i (s (e i)),
      fun s => funext fun i => by simp [a],fun s => funext fun j => by simp [a]⟩
  refine ⟨t,fun s i => ?_⟩
  have l : t s (e i) = f i (s i) := by simp [t]
  simp only [noise,l,f]
  by_cases c : p i = q (e i) ∧ u i = v (e i)
  · rw [ite_eq_left c,c.1,c.2]
    exact ⟨rfl,fun _ => rfl⟩
  have b := (w i).resolve_left c
  rw [ite_eq_right c,b.1,b.2]
  cases s i <;> simp [bit]
  intros
  ring

variable [Fintype H] [Fintype K]

lemma Affine.matching (a : Affine Z u) (b : Affine W v)
    (hp : Interior p) (hq : Interior q) (hu : ∀ i, ∃ Q, Isolates Q u i)
    (hv : ∀ j, ∃ Q, Isolates Q v j) (l : ∀ Q, moments p Z Q = moments q W Q) (i : H) :
    ∃ j, Match (p i) (u i) (q j) (v j) := by
  obtain ⟨Q,w⟩ := hu i
  have g := Proof.moment_scan _ _ _ hp a hu
  have r := Proof.moment_scan _ _ _ hq b hv
  have m := (g.1 Q).mpr ⟨i,w⟩
  have t := g.2.1 Q i w
  rw [l] at m t
  obtain ⟨j,w'⟩ := (r.1 Q).mp m
  exact ⟨j,t.matching (r.2.1 Q j w')⟩

lemma Affine.couple (a : Affine Z u) (b : Affine W v)
    (hp : Interior p) (hq : Interior q) (hu : ∀ i, ∃ Q, Isolates Q u i)
    (hv : ∀ j, ∃ Q, Isolates Q v j)
    (k : mean p Z = mean q W) (l : ∀ Q, moments p Z Q = moments q W Q) :
    ∃ t : Switch H ≃ Switch K, (∀ s, weight p s = weight q (t s)) ∧ ∀ s, Z s = W (t s) := by
  obtain ⟨e,w⟩ := reindex_match hu hv (a.matching b hp hq hu hv l)
    (b.matching a hq hp hv hu (fun Q => (l Q).symm))
  obtain ⟨t,g⟩ := coordinates e w
  refine ⟨t,fun s => Fintype.prod_equiv e _ _ (fun i => (g s i).1),fun s => funext fun xy => ?_⟩
  have c := a.centered p s xy
  rw [k,Fintype.sum_equiv e _ (fun j => noise q j (t s) * v j xy)
    (fun i => (g s i).2 xy),← b.centered] at c
  exact sub_left_inj.mp c

lemma law_moments (m : ∀ f : Metric X → ℝ,
    expect p (fun s => f (Z s)) = expect q (fun s => f (W s))) :
    mean p Z = mean q W ∧ ∀ Q, moments p Z Q = moments q W Q := by
  have l : mean p Z = mean q W := funext fun xy => m (fun d => d xy)
  refine ⟨l,fun Q => ?_⟩
  unfold moments
  dsimp only
  rw [l]
  congr 1
  · exact m (fun d => (Q.eval (d - mean q W))^2)
  · exact m (fun d => (Q.eval (d - mean q W))^3)
  · exact m (fun d => (Q.eval (d - mean q W))^4)
  exact funext fun xy => m (fun d => (d xy - mean q W xy) * Q.eval (d - mean q W))

/-- `thm:law` Joint contrast moments characterize the full metric law across affine models. -/
theorem Proof.display_law {X H K : Type} [Fintype H] [Fintype K]
    (Z : Switch H → Metric X) (W : Switch K → Metric X)
    (u : H → Metric X) (v : K → Metric X)
    (p : H → ℝ) (q : K → ℝ) (hp : Interior p) (hq : Interior q)
    (a : Affine Z u) (b : Affine W v)
    (hu : ∀ i, ∃ Q, Isolates Q u i) (hv : ∀ j, ∃ Q, Isolates Q v j) :
    (mean p Z = mean q W ∧ ∀ Q, moments p Z Q = moments q W Q) ↔
      ∀ f : Metric X → ℝ, expect p (fun s => f (Z s)) = expect q (fun s => f (W s)) := by
  refine ⟨?_,law_moments⟩
  rintro ⟨k,l⟩ f
  obtain ⟨t,r,w⟩ := a.couple b hp hq hu hv k l
  exact Fintype.sum_equiv t _ _ (fun s => by simp only [r,w])

end
end DistanceMoments
