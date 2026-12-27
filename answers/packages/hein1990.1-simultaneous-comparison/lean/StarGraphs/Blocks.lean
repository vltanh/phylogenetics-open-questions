module
public import StarGraphs.Defs
public section
namespace StarGraphs
variable {Q A : Type*} [DecidableEq A] {e : Q → A → Q → Prop} {f : Q → Prop}

private theorem forwardBlock {u v z c n m}
    (bl : Block e u c v n) {x w} (walk : Walk e v x w) (ed : Edit z x m) :
    ∃ y, Walk e u y w ∧ Edit (c::z) y (n+m) := by
  induction bl with
  | insert => exact ⟨_,walk,.insert _ ed⟩
  | pair _ he => exact ⟨_,.cons he walk,.pair _ _ ed⟩
  | skip he _ ih =>
    obtain ⟨y,ww,ee⟩ := ih walk
    exact ⟨_,.cons he ww,by simpa [Nat.add_assoc] using Edit.skip _ ee⟩

private theorem emptyEdit (x : List A) : Edit [] x x.length := by
  induction x with
  | nil => exact .nil
  | cons a x ih => simpa [Nat.add_comm] using Edit.skip a ih

private theorem prependSkip {u v b z n} (he : e u b v) (h : Blocks e f v z n) :
    Blocks e f u z (1+n) := by
  cases h with
  | stop tail =>
    obtain ⟨x,w,walk,fw,rfl⟩ := tail
    exact .stop ⟨_,w,.cons he walk,fw,by simp [Nat.add_comm]⟩
  | advance bl rest => simpa [Nat.add_assoc] using Blocks.advance (Block.skip he bl) rest

/-- Path block costs are exactly the unit edit costs to accepted endpoint words. -/
theorem blocks_iff (e : Q → A → Q → Prop) (f : Q → Prop) (u : Q) (z : List A) (n : ℕ) :
    Blocks e f u z n ↔ ∃ x w, Walk e u x w ∧ f w ∧ Edit z x n := by
  constructor
  · intro path
    induction path with
    | stop tail =>
      obtain ⟨x,w,walk,fw,rfl⟩ := tail
      exact ⟨_,_,walk,fw,emptyEdit _⟩
    | advance bl _ ih =>
      obtain ⟨x,w,walk,fw,ed⟩ := ih
      obtain ⟨y,ww,ee⟩ := forwardBlock bl walk ed
      exact ⟨_,_,ww,fw,ee⟩
  · rintro ⟨x,w,walk,fw,ed⟩
    induction ed generalizing u with
    | nil => cases walk; exact .stop ⟨[],_,.nil _,fw,rfl⟩
    | skip b _ ih => cases walk with | cons he tail => exact prependSkip he (ih _ tail)
    | insert c _ ih => exact .advance (.insert _ c) (ih _ walk)
    | pair c b _ ih => cases walk with | cons he tail => exact .advance (.pair _ he) (ih _ tail)

private theorem invertBlock {u : Q} {c : A} {z : List A} {n : ℕ}
    (h : Blocks e f u (c::z) n) : ∃ v a b, Block e u c v a ∧ Blocks e f v z b ∧ n=a+b := by
  cases h with | advance bl tail => exact ⟨_,_,_,bl,tail,rfl⟩

/-- A joint accepting path precisely synchronizes arbitrary single-graph alignments. -/
theorem joint_iff {k : ℕ} {Q : Fin k → Type*} (e : (i : Fin k) → Q i → A → Q i → Prop)
    (f : (i : Fin k) → Q i → Prop) (u : (i : Fin k) → Q i) (z : List A) (n : ℕ) :
    Joint e f u z n ↔ ∃ d : Fin k → ℕ, (∀ i, Blocks (e i) (f i) (u i) z (d i)) ∧
      n=∑ i,d i := by
  classical
  constructor
  · intro joint
    induction joint with
    | stop tails => exact ⟨_,fun i => .stop (tails i),rfl⟩
    | @advance u v c z d m blocks _ ih =>
      obtain ⟨t,all,rfl⟩ := ih
      exact ⟨fun i => d i+t i,fun i => .advance (blocks i) (all i),by simp [Finset.sum_add_distrib]⟩
  · rintro ⟨d,all,rfl⟩
    induction z generalizing u d with
    | nil =>
      exact .stop (fun i => by have h := all i; cases h with | stop t => exact t)
    | cons c z ih =>
      have dec (i : Fin k) : ∃ v a b, Block (e i) (u i) c v a ∧
          Blocks (e i) (f i) v z b ∧ d i=a+b := by
        exact invertBlock (all i)
      choose v a b edge tail eq using dec
      have cost : (∑ i,d i) = (∑ i,a i)+(∑ i,b i) := by simp [eq,Finset.sum_add_distrib]
      rw [cost]
      exact .advance edge (ih v b tail)

/-- Independent optima for one proposed center are attained simultaneously. -/
theorem joint_minimum {k : ℕ} {Q : Fin k → Type*}
    (e : (i : Fin k) → Q i → A → Q i → Prop) (f : (i : Fin k) → Q i → Prop)
    (u : (i : Fin k) → Q i) (z : List A)
    (feasible : ∀ i, ∃ n, Blocks (e i) (f i) (u i) z n) :
    Joint e f u z (∑ i,graphCost (e i) (f i) (u i) z) ∧
      ∀ n, Joint e f u z n → (∑ i,graphCost (e i) (f i) (u i) z) ≤ n := by
  classical
  refine ⟨(joint_iff e f u z _).mpr ⟨_,fun i => Nat.sInf_mem (s := {n | Blocks (e i) (f i) (u i) z n}) (feasible i),rfl⟩,?_⟩
  intro n hh
  obtain ⟨d,all,rfl⟩ := (joint_iff e f u z n).mp hh
  exact Finset.sum_le_sum (fun i _ => Nat.sInf_le (all i))

end StarGraphs
