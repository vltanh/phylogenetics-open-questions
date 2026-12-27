module

public import QfmExact.Refinement

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def supports : List Side :=
  [{0,1,2,3},{0,1,2,4},{0,1,2,5},{0,1,3,4},{0,1,3,5},{0,1,4,5},
   {0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{1,2,3,4},{1,2,3,5},
   {1,2,4,5},{1,3,4,5},{2,3,4,5}]

private def data : Input :=
  ⟨caterpillar.taxa,supports.map (fun V => (treeQuartet caterpillar V,1))⟩

private def seed : Side := {0,1,4,5}

private theorem exact_data : Same (Input.ofTree caterpillar (fun _ => 1)) data := by
  have nodup : supports.Nodup := by decide +kernel
  have cover : caterpillar.taxa.powersetCard 4 = supports.toFinset := by decide +kernel
  refine ⟨rfl, fun f => ?_⟩
  rw [tally_tree,cover,List.sum_toFinset _ nodup]
  simp [data,tally,List.map_map,Function.comp_def]

private instance feasibleDec (i : Input) (A : Side) : Decidable (Feasible i A) := by
  unfold Feasible; infer_instance

private instance eligibleDec (i : Input) (A L : Side) (x : ℕ) : Decidable (Eligible i A L x) := by
  unfold Eligible; infer_instance

private instance rankDec (i : Input) (A B : Side) : Decidable (RankLE i A B) := by
  unfold RankLE; infer_instance

private def isTop (A L : Side) (x : ℕ) : Bool :=
  decide (Eligible data A L x ∧ ∀ y ∈ data.taxa, Eligible data A L y →
    RankLE data (flip A y) (flip A x))

private def verify (n : ℕ) (A L : Side) (need : Bool) : Bool :=
  let next := need && !(decide (data.score A = 9))
  let good := decide (data.score A ≤ 9 ∧
    (data.score A = 9 → A ∈ caterpillar.splits ∧ A.card = 3))
  good && (!next || decide (∃ x ∈ data.taxa, Eligible data A L x)) &&
    match n with
    | 0 => decide (∀ x ∈ data.taxa, ¬ Eligible data A L x)
    | n+1 => decide (∀ x ∈ data.taxa, isTop A L x = true →
         verify n (flip A x) (insert x L) next = true)

private theorem corners :
    data.score seed = -2 ∧ (∀ x ∈ data.taxa, Eligible data seed ∅ x →
      data.score (flip seed x) = -3) := by decide +kernel

private theorem verified : verify 6 seed ∅ true = true := by decide +kernel

private theorem sound {L : Side} {n : ℕ} {ms : List ℕ} {need : Bool}
    (cert : verify n A L need = true) (tr : Trail data A L ms) :
    (need = true → ∃ C, IsPrefixCut A ms C ∧ data.score C = 9) ∧
      ∀ C, IsPrefixCut A ms C → data.score C ≤ 9 ∧
        (data.score C = 9 → C ∈ caterpillar.splits ∧ C.card = 3) := by
  induction ms generalizing n A L need with
  | nil =>
    rw [verify.eq_def] at cert
    simp only [Bool.and_eq_true, decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',
      Bool.and_eq_false_iff,Bool.not_eq_false'] at cert
    refine ⟨?_,?_⟩
    · intro h
      refine ⟨_,initial_cut _ _,?_⟩
      have k := cert.1.2
      have b : ¬ ∃ x ∈ data.taxa, Eligible data A L x := by
        rintro ⟨x,_,e⟩
        exact (trail_nil.mp tr) x e
      simp [b,h] at k
      exact k
    · rintro _ ⟨j,_,e⟩
      simp [after] at e
      rw [e]
      exact cert.1.1
  | cons x ms ih =>
    obtain ⟨b,u⟩ := trail_cons.mp tr
    have hx := (mem_sdiff.mp b.1.1).1
    have h : isTop A L x = true := decide_eq_true ⟨b.1, fun y _ hy => b.2 y hy⟩
    cases n with
    | zero =>
      rw [verify] at cert
      simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
      exact False.elim (cert.2 x hx b.1)
    | succ k =>
      rw [verify] at cert
      simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
      obtain ⟨attain,upper⟩ := ih (cert.2 x hx h) u
      constructor
      · intro yes
        by_cases e : data.score A = 9
        · exact ⟨A,initial_cut _ _,e⟩
        obtain ⟨C,pf,hc⟩ := attain (by simp [yes,e])
        exact ⟨C,prefix_cons.mpr (.inr pf),hc⟩
      · intro C pf
        rcases prefix_cons.mp pf with rfl|j
        · exact cert.1.1
        exact upper _ j

theorem escape :
    let input := Input.ofTree caterpillar (fun _ => 1)
    let start : Side := {0,1,4,5}
    start ∉ caterpillar.splits ∧ input.score start = -2 ∧
    (∀ taxon, Eligible input start ∅ taxon →
      input.score (flip start taxon) = -3) ∧
    (∀ moves, Pass input start moves →
      (∃ cut, IsPrefixCut start moves cut ∧ input.score cut = 9) ∧
      ∀ cut, IsPrefixCut start moves cut → input.score cut ≤ 9 ∧
        (input.score cut = 9 → cut ∈ caterpillar.splits ∧ cut.card = 3)) := by
  dsimp only
  refine ⟨by decide +kernel, (exact_data.score seed).trans corners.1,?_,?_⟩
  · intro i h
    have hi : Eligible data seed ∅ i := h
    exact (exact_data.score _).trans (corners.2 i (mem_sdiff.mp hi.1).1 hi)
  · intro ms p
    obtain ⟨lo,up⟩ := sound verified (pass_iff.mp (exact_data.pass p)).2
    simp only [exact_data.score]
    exact ⟨lo rfl,up⟩

end QfmExact
