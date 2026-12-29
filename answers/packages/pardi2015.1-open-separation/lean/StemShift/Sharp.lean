module

public import StemShift.ConeDefs
public import StemShift.Factor
import Mathlib.Tactic

@[expose] public noncomputable section
namespace StemShift.Cone
open scoped Classical

variable {G : Cone} {d : ℝ}

/-- A common positive displacement forces the two direct edges at t. -/
lemma direct (hd : 0 < d) (repeatFork : ∀ k, 0 ∈ G.table k → d ∈ G.table k)
    {b u v : ℝ} (hb : b ∈ G.B) (hu : u ∈ G.U) (hv : v ∈ G.V)
    (mu : ∀ s ∈ G.U, s ≤ u) (mv : ∀ s ∈ G.V, s ≤ v) :
    d ∈ G.A ∧ b+u ∈ G.X ∧ b+v ∈ G.Y := by
  obtain ⟨a,ha⟩ := G.a
  have pa := G.ha a ha
  have pb := G.hb b hb
  obtain ⟨x,hx,mx⟩ := G.X.exists_max_image id G.x
  have first : d ∈ G.A ∧ b+v ∈ G.Y := by
    have base : 0 ∈ G.table (a+x,b+v) :=
      Or.inl ⟨rfl,Or.inl ⟨⟨a,ha,x,hx,rfl⟩,⟨b,hb,v,hv,rfl⟩⟩⟩
    have no : a+x ∉ G.X := fun h => (not_lt_of_ge (mx _ h)) (lt_add_of_pos_left x pa)
    rcases repeatFork _ base with ⟨h,_⟩|⟨h,w⟩|⟨_,_,w⟩
    · exact (hd.ne' h).elim
    · change G.atFirst (a+x) (b+v) at w
      rcases w with ⟨f,_⟩|⟨f,_⟩|⟨_,f⟩
      · exact (no f).elim
      · exact (no f).elim
      exact ⟨h,f⟩
    · exact (not_lt_of_ge (mv _ w) (lt_add_of_pos_left v pb)).elim
  obtain ⟨y,hy,my⟩ := G.Y.exists_max_image id ⟨_,first.2⟩
  have base : 0 ∈ G.table (b+u,a+y) :=
    Or.inl ⟨rfl,Or.inr ⟨⟨b,hb,u,hu,rfl⟩,⟨a,ha,y,hy,rfl⟩⟩⟩
  have no : a+y ∉ G.Y := fun h => (not_lt_of_ge (my _ h)) (lt_add_of_pos_left y pa)
  refine ⟨first.1,?_,first.2⟩
  rcases repeatFork _ base with ⟨h,_⟩|⟨_,w⟩|⟨_,w,_⟩
  · exact (hd.ne' h).elim
  · change G.atFirst (b+u) (a+y) at w
    rcases w with ⟨f,_⟩|⟨f,_⟩|⟨_,f⟩
    · exact f
    · exact f
    exact (no f).elim
  exact (not_lt_of_ge (mu _ w) (lt_add_of_pos_left u pb)).elim


lemma fullRow (hs : G.separated) {b u v : ℝ} (hb : b ∈ G.B)
    (hu : u ∈ G.U) (hv : v ∈ G.V) (mu : ∀ s ∈ G.U, s ≤ u)
    (x : b+u ∈ G.X) (y : b+v ∈ G.Y) :
    G.row (b+u) (b+v) = (G.A : Set ℝ) := by
  ext h
  constructor
  · rintro (⟨_,⟨p,_⟩|⟨_,q⟩⟩|⟨t,_⟩|⟨_,p,_⟩)
    · exact (hs.1 _ ⟨b,hb,u,hu,rfl⟩ p).elim
    · exact (hs.2.1 _ ⟨b,hb,v,hv,rfl⟩ q).elim
    · exact t
    exact (not_lt_of_ge (mu _ p) (lt_add_of_pos_left u (G.hb _ hb))).elim
  exact fun t => Or.inr (Or.inl ⟨t,Or.inl ⟨x,y⟩⟩)

theorem obstruction (G : Cone) (hs : G.separated) (D : Finset ℝ)
    (nonneg : ∀ t ∈ D, 0 ≤ t) (zero : 0 ∈ D) (d : ℝ) (pos : 0 < d) (hd : d ∈ D)
    (s : ℝ × ℝ → Set ℝ) (nn : ∀ k x, x ∈ s k → 0 ≤ x) :
    ¬ ∀ k, adds D (s k) (G.table k) := by
  intro all
  have rep := recurs D s G.table nonneg nn all d hd
  obtain ⟨b,hb⟩ := G.b
  obtain ⟨u,hu,mu⟩ := G.U.exists_max_image id G.u
  obtain ⟨v,hv,mv⟩ := G.V.exists_max_image id G.v
  obtain ⟨da,x,y⟩ := direct pos rep hb hu hv mu mv
  have rowEq := fullRow hs hb hu hv mu x y
  have translated : G.arm (d+(b+u)) := by
    have base : 0 ∈ G.table (d+(b+u),b+v) :=
      Or.inl ⟨rfl,Or.inl ⟨⟨d,da,_,x,rfl⟩,⟨b,hb,v,hv,rfl⟩⟩⟩
    rcases rep _ base with ⟨h,_⟩|⟨_,w⟩|⟨_,_,w⟩
    · exact (pos.ne' h).elim
    · change G.atFirst (d+(b+u)) (b+v) at w
      rcases w with ⟨f,_⟩|⟨f,_⟩|⟨f,_⟩
      · exact Or.inl f
      · exact Or.inl f
      exact Or.inr f
    exact (not_lt_of_ge (mv _ w) (lt_add_of_pos_left v (G.hb _ hb))).elim
  have shift : adds D (s (b+u,b+v)) (G.A : Set ℝ) := by
    rw [← rowEq]
    exact all _
  obtain ⟨_,_,r,hr,_⟩ := (shift d).mp da
  have ar : r ∈ G.A := (shift r).mpr ⟨0,zero,r,hr,(zero_add r).symm⟩
  have ad : d+r ∈ G.A := (shift _).mpr ⟨d,hd,r,hr,rfl⟩
  have eq := hs.2.2 r ar (d+r) ad _ _ translated (Or.inl x) (by ring)
  exact (lt_add_of_pos_left r pos).ne eq

end StemShift.Cone
