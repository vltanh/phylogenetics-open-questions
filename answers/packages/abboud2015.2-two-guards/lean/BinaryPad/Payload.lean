module
public import BinaryPad.Clauses
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter
variable {k : ℕ}

theorem raw_mem (l : List ℕ) (i : Fin k) (v : Vector) (a : Letter)
    (h : a ∈ raw l i v) : a = dot ∨ a = mark := by
  obtain ⟨j,_,z⟩ := List.mem_flatMap.mp h
  unfold slot at z
  split at z <;> simp at z <;> aesop

theorem floor_sub (l : List ℕ) (i : Fin k) (v : Vector) :
    (floorWord k l).Sublist (payload l i v) := by
  unfold payload
  split
  · exact List.sublist_append_left _ _
  exact List.sublist_append_right _ _

theorem payload_bound (l : List ℕ) (i : Fin k) (v : Vector) :
    Clean (payload l i v) ∧ (payload l i v).length ≤ maxSize k l := by
  constructor
  · intro a h
    have z : a = flat ∨ a ∈ raw l i v := by
      unfold payload floorWord at h
      split at h <;> simp at h <;> tauto
    rcases z with rfl|z
    · rfl
    rcases raw_mem _ _ _ _ z with rfl|rfl <;> rfl
  have h : (raw l i v).length ≤ countCols k l*countCols k l + countCols k l := by
    simpa only [raw,cols_length] using code_bound (countCols k l) (cols k l) (permits i v)
  unfold payload
  split <;> simp only [List.length_append,floorWord,List.length_replicate,maxSize] <;> omega

theorem raw_test (k : ℕ) (hk : 0 < k) (l : List ℕ) (hl : 0 < l.length) (x : Fin k → Vector) :
    beats (fun i => raw l i (x i)) (low k l) ↔ covers l x := by
  let p := fun a => ∀ i, permits i (x i) a
  have u : l.length ≤ hits (cols k l) p ↔ covers l x := (column_test l x).2
  rw [← u]
  constructor
  · rintro ⟨w,g,h⟩
    have z := code_upper hk (countCols k l) (cols k l) (fun i => permits i (x i))
      (cols_length k l).le w h
    rw [cols_length] at z
    unfold low at g
    unfold p
    omega
  intro h
  refine ⟨code (countCols k l) (cols k l) p,?_,fun i => code_sub _ _ _ _ (fun a g => g i)⟩
  rw [code_size,cols_length,low]
  omega

theorem no_mix (base a b x : Word)
    (h : x.Sublist (base ++ a)) (g : x.Sublist (b ++ base))
    (e : ∀ c ∈ base, c ∉ b) (d : ∀ c ∈ base, c ∉ a)
    (l : base.length < x.length) : ∀ c ∈ x, c ∉ base := by
  obtain ⟨p,q,rfl,m,n⟩ := List.sublist_append_iff.mp h
  obtain ⟨s,t,w,u,v⟩ := List.sublist_append_iff.mp g
  cases p with
  | nil =>
    intro c hc j
    exact d c j (n.subset hc)
  | cons c p =>
    cases s with
    | nil =>
      simp only [List.nil_append] at w
      subst t
      exact False.elim ((Nat.not_le.mpr l) v.length_le)
    | cons a s =>
      simp only [List.cons_append,List.cons.injEq] at w
      exact False.elim (e c (m.subset (by simp)) (u.subset (by simp [w.1])))

theorem payload_test (k : ℕ) (hk : 2 ≤ k) (l : List ℕ) (hl : 0 < l.length)
    (x : Fin k → Vector) :
    beats (fun i => payload l i (x i)) (low k l) ↔ covers l x := by
  rw [← raw_test k (by omega) l hl]
  constructor
  · rintro ⟨w,g,s⟩
    let j : Fin k := ⟨0,by omega⟩
    let m : Fin k := ⟨1,by omega⟩
    have dis (i : Fin k) (a : Letter) (h : a ∈ floorWord k l) : a ∉ raw l i (x i) := by
      have e := (List.mem_replicate.mp h).2
      subst a
      intro r
      rcases raw_mem _ _ _ _ r with t|t <;> contradiction
    have r := no_mix (floorWord k l) (raw l j (x j)) (raw l m (x m)) w
      (by simpa [payload,j] using s j) (by simpa [payload,m] using s m)
      (dis m) (dis j) (by simpa [floorWord] using g)
    refine ⟨w,g,fun i => ?_⟩
    have u := s i
    simp only [payload] at u
    split at u
    · exact u.of_sublist_append_right r
    exact u.of_sublist_append_left r
  rintro ⟨w,g,s⟩
  refine ⟨w,g,fun i => ?_⟩
  simp only [payload]
  split
  · exact List.sublist_append_of_sublist_right (s i)
  exact List.sublist_append_of_sublist_left (s i)

theorem list_test (k : ℕ) (hk : 2 ≤ k) (l : List ℕ) (hl : 0 < l.length)
    (X : Fin k → List Vector) :
    ¬ Lonely (choiceLists l X) (low k l) ↔ feasible l X := by
  constructor
  · intro h
    unfold Lonely at h
    push Not at h
    obtain ⟨w,g,p⟩ := h
    have q (i : Fin k) : ∃ v ∈ X i, w.Sublist (payload l i v) := by
      obtain ⟨t,b,c⟩ := g i
      obtain ⟨v,u,rfl⟩ := List.mem_map.mp b
      exact ⟨v,u,c⟩
    choose x z using q
    exact ⟨x,fun i => (z i).1,(payload_test k hk l hl x).mp ⟨w,p,fun i => (z i).2⟩⟩
  rintro ⟨x,s,c⟩ h
  obtain ⟨w,p,q⟩ := (payload_test k hk l hl x).mpr c
  exact Nat.not_le.mpr p (h w fun i => ⟨payload l i (x i),List.mem_map.mpr ⟨x i,s i,rfl⟩,q i⟩)

end BinaryPad
