module

public import CoverTransfer.Uncut
public import CoverTransfer.ZigDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

/-- The omitted incoming edge in Case 1 violates (36) for the stated zero multipliers. -/
theorem omittedDual {S : Type} [Fintype S] (δ : ℝ) (β γ : S → ℝ)
    (assigned : δ = 1) (u : ∀ i, β i = 0) (v : ∀ i, γ i = 0) : ¬dual36 δ β γ := by
  simp [dual36,assigned,u,v]

/-- Local rows of the relaxation for half-valued rails and integral tips. -/
theorem halfRows (x : ℝ) (unit : x = 0 ∨ x = 1) :
    lpIncoming (1/2) x (1/2) 0 ∧ lpOrdinary x (1/2) (1/2) ∧
    lpOrdinary (1/2) x (1/2) ∧ lpOrdinary x x 0 ∧ lpOrdinary (1/2) (1/2) 0 := by
  rcases unit with rfl|rfl <;> norm_num [lpIncoming,lpOrdinary]

theorem relaxationGap {R : Type} (B : Scaffold R Unit) (t : ℕ) :
    IsLeast (netScores (fun _ : Inc Unit => ()) (railOrder (fun _ => ())) B t) (4+t) := by
  have e (c : Unit → Bool) : uncut (fun _ : Inc Unit => ()) c = 1 := by simp [uncut]
  simpa only [e,Fintype.card_unit,mul_one] using
    uncutIdentity (fun _ : Inc Unit => ()) _ (railSchedule _).1 B t (fun _ => false)
      (fun x => le_of_eq (by rw [e,e]))

theorem replayLeft (k : ℕ) :
    Replay (events (List.replicate k allLeft)) {false} ∧
    leftChoices (List.replicate k allLeft) := by
  constructor
  · induction k with
    | zero => exact .nil
    | succ k ih =>
      rw [List.replicate_succ,events,List.flatMap_cons]
      exact .restrictCase (.unionCase ih (by decide) (by simp)) (by decide)
  intro z h
  rw [(List.mem_replicate.mp h).2]
  exact ⟨rfl,rfl⟩

private theorem segment (x y a b : Bool) :
    1 ≤ move x y + (move x a + move a false) + (move y b + move b true) := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

private theorem repeatedLow (Z : List Zig) (same : leftChoices Z) (u : Bool) :
    Z.length ≤ path u (zigRail Z false) false +
      (Z.map fun z => zigFee z false + zigFee z true).sum := by
  induction Z generalizing u with
  | nil => simp
  | cons z zs ih =>
    have small := ih (fun q hq => same q (by simp [hq])) (z.port false true)
    have step : 1 ≤ move (z.port false false) (z.port false true) +
        zigFee z false + zigFee z true := by
      obtain ⟨e,f⟩ := same z (by simp)
      unfold zigFee
      rw [e,f]
      exact segment _ _ _ _
    have eq : path u (zigRail (z :: zs) false) false =
        move u (z.port false false) +
        (move (z.port false false) (z.port false true) +
          path (z.port false true) (zigRail zs false) false) := by
      simp only [path,zigRail,List.flatMap_cons,zigPorts,List.cons_append,List.nil_append,flips]
    rw [eq,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem anyLeftLabelling (root : Bool) (gate : Bool → Bool) (Z : List Zig)
    (same : leftChoices Z) : Z.length ≤ zigScore root gate Z := by
  have low := repeatedLow Z same (gate false)
  rw [zigScore,zigSpine]
  unfold path at low ⊢
  rw [List.cons_append,flips]
  omega

private theorem constantSpine (k : ℕ) (b : Bool) :
    path b (zigRail (List.replicate k opposite) b) false = move b false ∧
    path false (zigRail (List.replicate k allLeft) b) false = 0 := by
  induction k with
  | zero => simp [path,zigRail,flips,move]
  | succ k ih =>
    have e (z : Zig) : zigRail (List.replicate (k+1) z) b =
        z.port b false :: z.port b true :: zigRail (List.replicate k z) b := by
      simp [zigRail,List.replicate_succ,zigPorts]
    rw [e,e]
    unfold path at *
    simp only [opposite,allLeft,List.cons_append,flips] at *
    simp [ih.1,ih.2,move]

theorem explicitZig (k : ℕ) (positive : 0 < k) :
    zigScore false (fun _ => false) (List.replicate k opposite) = 2 ∧
    zigScore false (fun _ => false) (List.replicate k allLeft) = k := by
  have c (z : Zig) (b : Bool) : zigSpine false (fun _ => false) (List.replicate k z) b =
      path false (zigRail (List.replicate k z) b) false := by
    simp only [zigSpine,path,List.cons_append,flips,move,ite_true,zero_add]
  have t : path false (zigRail (List.replicate k opposite) true) false = 2 ∨ k = 0 := by
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      have h := (constantSpine k true).1
      have e : zigRail (List.replicate (k+1) opposite) true =
          true :: true :: zigRail (List.replicate k opposite) true := by
        simp [zigRail,List.replicate_succ,zigPorts,opposite]
      left
      rw [e]
      unfold path at *
      rw [List.cons_append,flips,List.cons_append,flips,h]
      rfl
  rcases t with t|t
  · simp only [zigScore,c,t,(constantSpine k false).1,(constantSpine k false).2,
      (constantSpine k true).2,List.map_replicate,List.sum_replicate]
    simp [zigFee,opposite,allLeft,move]
  omega

private theorem zeroWires (Z : List Zig) (a : true ∉ zigRail Z false)
    (b : true ∉ zigRail Z true) :
    Z.length ≤ (Z.map fun z => zigFee z false + zigFee z true).sum := by
  induction Z with
  | nil => simp
  | cons z zs ih =>
    have e (p : Bool) : true ∉ zigPorts z p ∧ true ∉ zigRail zs p := by
      have f : true ∉ zigRail (z::zs) p := by cases p <;> assumption
      simpa only [zigRail,List.flatMap_cons,List.mem_append,not_or] using f
    have q : z.port (z.pick true) true = false := by
      have h := (e (z.pick true)).1
      simp [zigPorts] at h
      exact h.2
    have step : 1 ≤ zigFee z true := by
      rw [zigFee,q]
      cases z.label true <;> decide
    have prev := ih (e false).2 (e true).2
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem zigMinimum (k : ℕ) (large : 2 ≤ k) : IsLeast (zigScores k) 2 := by
  constructor
  · exact ⟨_,_,_,List.length_replicate,(explicitZig k (by omega)).1⟩
  rintro _ ⟨root,gate,Z,rfl,rfl⟩
  have pos (b : Bool) (h : true ∈ zigRail Z b) : 2 ≤ zigSpine root gate Z b :=
    le_add_left (twoEnds _ (List.mem_cons_of_mem _ h))
  rw [zigScore]
  by_cases a : true ∈ zigRail Z false
  · have h := pos false a
    omega
  by_cases b : true ∈ zigRail Z true
  · have h := pos true b
    omega
  have h := zeroWires Z a b
  omega

private theorem replayChoices (Z : List Zig) (S : Finset Bool) (h : Replay (events Z) S) :
    leftChoices Z := by
  have u : ∀ d ∈ events Z, d.2 = false := by
    generalize events Z = l at *
    induction h with
    | nil => simp
    | unionCase _ _ _ ih | restrictCase _ _ ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hs
      · rfl
      exact ih d hs
  intro z hz
  exact ⟨u (false,z.pick false) (List.mem_flatMap.mpr ⟨z,hz,by simp⟩),
    u (true,z.pick true) (List.mem_flatMap.mpr ⟨z,hz,by simp⟩)⟩

theorem alternatingRatio (k : ℕ) (large : 2 ≤ k) :
    IsLeast (zigScores k) 2 ∧
    IsLeast {s | ∃ root gate Z, List.length Z = k ∧ Replay (events Z) {false} ∧
      zigScore root gate Z = s} k := by
  refine ⟨zigMinimum k large, ⟨_,_,_,List.length_replicate,(replayLeft k).1,
    (explicitZig k (by omega)).2⟩,?_⟩
  rintro _ ⟨root,gate,Z,rfl,h,rfl⟩
  exact anyLeftLabelling root gate Z (replayChoices Z _ h)

end
end CoverTransfer
