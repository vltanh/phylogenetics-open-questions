module
public import ArityThreshold.Fibre
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {n : ℕ} {M : Net n} {a b c d p q u v z t : Fin M.size} {X : Finset (Fin n)}
    {E F : Edges M.size} {x y : Fin n}

theorem degree_pair {s : ℕ} {p : Fin s → Prop} (h : 2 ≤ deg p) :
    ∃ a b, p a ∧ p b ∧ a ≠ b := by
  unfold deg at h
  obtain ⟨a,b,i,j,ne⟩ := one_lt_card_iff.mp h
  exact ⟨a,b,(mem_filter.mp i).2,(mem_filter.mp j).2,ne⟩

theorem degree_pos {s : ℕ} {p : Fin s → Prop} (h : 1 ≤ deg p) :
    ∃ a, p a := by
  unfold deg at h
  obtain ⟨a,i⟩ := card_pos.mp h
  exact ⟨a,(mem_filter.mp i).2⟩

theorem Net.Valid.reduced (m : M.Valid) : Reduced M := by
  obtain ⟨_,r,_,out,tip,int,recov⟩ := m
  have acy : DAG M.edge := fun v => (r v).2
  have cases (v) (hv : ∀ i, M.leaf i ≠ v) :
      (∃ p q, M.edge v p ∧ M.edge v q ∧ p ≠ q) ∨
      (∃ p q, M.edge p v ∧ M.edge q v ∧ p ≠ q) := by
    by_cases vr : v = M.root
    · subst v; exact Or.inl (degree_pair out)
    rcases int v vr hv with a|a
    · exact Or.inl (degree_pair a.2)
    exact Or.inr (degree_pair a.1.ge)
  refine ⟨fun v => (r v).1,acy,?_,?_,cases,?_⟩
  · intro x v e
    have g : 0 < deg (M.edge (M.leaf x)) := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact (ne_of_gt g) (tip x).2
  · intro u
    let A := univ.filter fun a => Reach M.edge u a
    obtain ⟨v,hv,hi⟩ := exists_max_image A (depth M.edge)
      ⟨u,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
    have uv := (mem_filter.mp hv).2
    by_contra! bad
    have l (x) : M.leaf x ≠ v := by
      intro e; exact bad x (by rw [e]; exact uv)
    have pos : ∃ w, M.edge v w := by
      by_cases vr : v = M.root
      · subst v; exact degree_pos (by omega)
      rcases int v vr l with z|z
      · exact degree_pos (le_trans (by decide) z.2)
      exact degree_pos z.2.ge
    obtain ⟨w,e⟩ := pos
    exact (not_lt.mpr (hi w (mem_filter.mpr ⟨mem_univ _,uv.tail e⟩)))
      (acy.lt (.single e) (acy.ne e))
  intro v all
  apply recov
  intro x
  by_cases vr : v = M.root
  · exact Or.inl vr
  by_cases vl : v = M.leaf x
  · exact Or.inr (Or.inl vl)
  exact Or.inr (Or.inr fun e => all x ⟨Ne.symm vr,Ne.symm vl,e⟩)

theorem vertex_cap {n k : ℕ} (M : Net n) (T : Finset (Fin n) → Net k)
    (m : M.Binary) (d : Deck M T) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, (T X).Binary) :
    M.size ≤ bound T := by
  have pos : 0 < (n-2).choose (k-2) := Nat.choose_pos (by omega)
  have w := deck_bound M T m.1.reduced d hk kn m.1.1 (fun X h => (lt X h).1.1)
  have le := (Nat.le_div_iff_mul_le pos).mpr w
  unfold bound
  omega

end ArityThreshold
