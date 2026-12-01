module
public import EditDetour.Slack
public import Mathlib.Data.Fintype.Card
public section
namespace EditDetour

private theorem appendRun {Q A} {e : Q → Option A → Q → Prop} {u v w x y}
    (p : Run e u x v) (q : Run e v y w) : Run e u (x++y) w := by
  induction p with
  | nil _ => exact q
  | cons a ed _ ih => cases a <;> exact .cons _ ed (ih q)

private theorem splitRun {Q A} {e : Q → Option A → Q → Prop} {u v z}
    (p : Run e u z v) : ∀ x y, z = x++y → ∃ m, Run e u x m ∧ Run e m y v := by
  induction p with
  | nil u =>
    intro x y eq
    cases x <;> simp_all
    exact ⟨u,.nil _,.nil _⟩
  | @cons u v w tail a ed rest ih =>
    intro x y he
    cases x with
    | nil =>
      simp only [List.nil_append] at he
      subst y
      exact ⟨_,.nil _,.cons a ed rest⟩
    | cons b xs =>
      cases a with
      | none =>
        obtain ⟨m,h,j⟩ := ih (b::xs) y he
        exact ⟨m,.cons none ed h,j⟩
      | some a =>
        change a::tail = b::(xs++y) at he
        obtain ⟨rfl,t⟩ := List.cons.inj he
        obtain ⟨m,h,j⟩ := ih xs y t
        exact ⟨m,.cons (some _) ed h,j⟩

private theorem statistics {z x : List Bool} {p : Nat} (h : Arm z x p) :
    z.length ≤ x.length+p ∧ z.count true ≤ x.count true+p := by
  induction h with
  | nil => simp
  | skip a _ ih => cases a <;> simp_all [List.count_cons] <;> omega
  | emit c a _ ih => cases c <;> cases a with
    | none => simp_all [armCost,prepend,List.count_cons] <;> omega
    | some a => cases a <;> simp_all [armCost,prepend,List.count_cons] <;> omega

private theorem diagonal_word (z : List Bool) :
    Arm z (List.replicate (z.count false) false) (z.count true) := by
  induction z with
  | nil => exact .nil
  | cons a xs ih =>
    cases a
    · simpa [armCost,prepend,List.count_cons,List.replicate_succ] using (Arm.emit false (some false) ih)
    · simpa [armCost,prepend,List.count_cons,Nat.add_comm] using (Arm.emit true none ih)

private theorem matched (n k : Nat) (p : Fin (n+1) × Fin (k+1)) :
    edit (leftPart p ++ rightPart p) (List.replicate n false) ≤ k := by
  have a := diagonal_word (leftPart p ++ rightPart p)
  have hi : p.1.val ≤ n := Nat.lt_succ_iff.mp p.1.isLt
  have hj : p.2.val ≤ k := Nat.lt_succ_iff.mp p.2.isLt
  have hz : (leftPart p ++ rightPart p).count false = n := by
    simp [leftPart,rightPart,List.count_replicate] <;> omega
  have ho : (leftPart p ++ rightPart p).count true = k := by
    simp [leftPart,rightPart,List.count_replicate] <;> omega
  rw [hz,ho] at a
  exact (pair_optimum _ _).2 _ a

private theorem cross {n k : Nat} (p q : Fin (n+1) × Fin (k+1))
    (h : edit (leftPart p ++ rightPart q) (List.replicate n false) ≤ k)
    (j : edit (leftPart q ++ rightPart p) (List.replicate n false) ≤ k) : p=q := by
  have ab := statistics (pair_optimum (leftPart p ++ rightPart q) (List.replicate n false)).1
  have ba := statistics (pair_optimum (leftPart q ++ rightPart p) (List.replicate n false)).1
  have p₁ := p.1.isLt
  have p₂ := p.2.isLt
  have q₁ := q.1.isLt
  have q₂ := q.2.isLt
  simp [leftPart,rightPart, List.count_replicate] at ab ba h j
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Any ordinary epsilon-NFA for the unrestricted detour language of two identical
unary endpoints with slack 2k needs at least the full rectangular fooling set. -/
theorem state_lower {Q} [Fintype Q] (n k : Nat) (e : Q → Option Bool → Q → Prop)
    (start final : Q → Prop)
    (recognizes : ∀ z, accepts e start final z ↔
      edit z (List.replicate n false) + edit z (List.replicate n false) ≤ 2*k) :
    (n+1)*(k+1) ≤ Fintype.card Q := by
  classical
  have witness (i : Fin (n+1) × Fin (k+1)) :
      ∃ m u v, start u ∧ final v ∧ Run e u (leftPart i) m ∧ Run e m (rightPart i) v := by
    obtain ⟨u,v,hu,hv,r⟩ := (recognizes (leftPart i ++ rightPart i)).mpr (by have := matched n k i; omega)
    obtain ⟨m,a,b⟩ := splitRun r _ _ rfl
    exact ⟨m,u,v,hu,hv,a,b⟩
  choose m u v hs hf pre post using witness
  have inj : Function.Injective m := by
    intro i j eq
    apply cross
    · have b := (recognizes _).mp ⟨u i,v j,hs i,hf j,appendRun (eq ▸ pre i) (post j)⟩
      omega
    · have b := (recognizes _).mp ⟨u j,v i,hs j,hf i,appendRun (eq.symm ▸ pre j) (post i)⟩
      omega
  simpa using Fintype.card_le_of_injective m inj

end EditDetour
