module
public import LongEdgeParsimony.Defs

@[expose] public section
namespace LongEdgeParsimonyProof
open LongEdgeParsimony Finset Relation

namespace Decomposition

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
  {T : LongEdgeParsimony.BinaryTree V} {D : V → Bits b} {w : Fin b → ℕ}
  {I J K : Finset (Fin b)} {x y z : Bits b}

abbrev Net (b : ℕ) := Finset (Bits b × Bits b)

def Link (E : Net b) (u v : Bits b) : Prop := (u,v) ∈ E ∨ (v,u) ∈ E

noncomputable def cost (w : Fin b → ℕ) (E : Net b) := ∑ e ∈ E, CubeLength w e.1 e.2

noncomputable def Side (D : V → Bits b) (T : LongEdgeParsimony.BinaryTree V) (i : Fin b) (a : Bool) :=
  (Leaves T).filter fun v => D v i = a

def Different (D : V → Bits b) (T : LongEdgeParsimony.BinaryTree V) : Prop :=
  ∀ i j, i ≠ j →
    (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j)

lemma same_bool {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma side_ne (hd : Different D T) {i j : Fin b} (h : i ≠ j) (a c : Bool) :
    Side D T i a ≠ Side D T j c := by
  intro e
  obtain ⟨⟨v,hv,ne⟩,u,hu,eq⟩ := hd i j h
  have ev := Finset.ext_iff.mp e v
  have eu := Finset.ext_iff.mp e u
  simp [Side,hv,hu] at ev eu
  have : ∀ x y z p q : Bool, x ≠ y → (x = p ↔ y = q) → (z = p ↔ z = q) → False := by decide
  rw [eq] at eu
  exact this _ _ _ _ _ ne ev eu

lemma mirror {i j : Fin b} {a c : Bool} (h : PatternsOn D T i j a c) :
    PatternsOn D T j i c a := by
  obtain ⟨v,hv,h₁,h₂⟩ := h
  exact ⟨v,hv,h₂,h₁⟩

lemma terminal_ok {v : V} (h : v ∈ Leaves T) : Eligible D T K (Project K (D v)) := by
  intro i hi j hj
  exact ⟨v,h,by simp [Project,hi],by simp [Project,hj]⟩

lemma walk (hd : Different D T) {v : V} (hv : v ∈ Leaves T)
    (E : Net b) (hedge : ∀ u z, CubeEdge K u z → Eligible D T K u → Eligible D T K z →
      (u,z) ∈ E) (hx : Eligible D T K x) (outside : ∀ i ∉ K, x i = false) :
    ReflTransGen (Link E) x (Project K (D v)) := by
  classical
  let diff (z : Bits b) := K.filter fun i => z i ≠ D v i
  suffices aux : ∀ s : Finset (Fin b), ∀ y : Bits b, diff y = s → Eligible D T K y →
      (∀ i ∉ K, y i = false) → ReflTransGen (Link E) y (Project K (D v)) from
    aux (diff x) x rfl hx outside
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rintro y rfl hy ho
    by_cases ns : (diff y).Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image (diff y)
        (fun i => (Side D T i (y i)).card) ns
      obtain ⟨hiK,hne⟩ := mem_filter.mp hi
      let z := Function.update y i (D v i)
      have zi : z i = D v i := by simp [z]
      have zj (j) (h : j ≠ i) : z j = y j := Function.update_of_ne h _ _
      have ok (j) (hj : j ∈ K) : PatternsOn D T i j (z i) (z j) := by
        by_cases eq : j = i
        · subst j; exact ⟨v,hv,zi.symm,zi.symm⟩
        rw [zi,zj _ eq]
        by_contra bad
        have hdiff : j ∈ diff y :=
          mem_filter.mpr ⟨hj,fun e => bad ⟨v,hv,rfl,e.symm⟩⟩
        have sub : Side D T j (y j) ⊆ Side D T i (y i) := by
          intro u hu
          obtain ⟨m,e⟩ := mem_filter.mp hu
          have ht : D u i ≠ D v i := fun a => bad ⟨u,m,a,e⟩
          exact mem_filter.mpr ⟨m,same_bool ht hne⟩
        exact (not_lt.mpr (hmin j hdiff))
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,side_ne hd eq _ _⟩))
      have hz : Eligible D T K z := by
        intro j hj k hk
        by_cases a : j = i
        · subst j; exact ok k hk
        by_cases c : k = i
        · subst k; exact mirror (ok j hj)
        rw [zj _ a,zj _ c]
        exact hy j hj k hk
      have step : CubeEdge K y z :=
        ⟨i,hiK,by rwa [zi],fun j h => (zj j h).symm⟩
      have d : diff z = (diff y).erase i := by
        ext j
        by_cases e : j = i
        · subst j; simp [diff,zi]
        simp [diff,zj j e,e]
      refine ReflTransGen.head (Or.inl (hedge y z step hy hz))
        (ih _ (erase_ssubset hi) z d hz ?_)
      intro j hj
      rw [zj j (by rintro rfl; contradiction),ho j hj]
    have eq : y = Project K (D v) := by
      funext i
      by_cases h : i ∈ K
      · have hh : y i = D v i := by
          by_contra e
          exact ns ⟨i,mem_filter.mpr ⟨h,e⟩⟩
        simp [Project,h,hh]
      simp [Project,h,ho i h]
    rw [eq]

lemma optimum (hd : Different D T) (w : Fin b → ℕ) (K : Finset (Fin b)) :
    ∃ E, SteinerWitness D T K E ∧ SteinerMinimum D T w K = cost w E := by
  classical
  let E : Net b := univ.filter fun e =>
    CubeEdge K e.1 e.2 ∧ Eligible D T K e.1 ∧ Eligible D T K e.2
  have ok : SteinerWitness D T K E := by
    constructor
    · intro e h; exact (mem_filter.mp h).2
    intro a ha c hc
    apply walk hd hc E (fun u z e h k => mem_filter.mpr ⟨mem_univ _,e,h,k⟩) (terminal_ok ha)
    intro i hi; simp [Project,hi]
  exact Nat.sInf_mem (s := {r | ∃ F, SteinerWitness D T K F ∧ r = cost w F})
    ⟨_,E,ok,rfl⟩

lemma min_le {E : Net b} (h : SteinerWitness D T K E) :
    SteinerMinimum D T w K ≤ cost w E :=
  Nat.sInf_le (s := {r | ∃ F, SteinerWitness D T K F ∧ r = cost w F}) ⟨E,h,rfl⟩

end Decomposition
end LongEdgeParsimonyProof
