module

public import LinkedNetwork.Trace
public import LinkedNetwork.Dispatch

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b v : ℕ} {D : Scheme n b} {N : Network n v} {S : State n}

lemma base_ok (N : Network n v) : separate (start N) := by
  intro i j e
  change N.sample i = N.sample j at e
  simp [start,e]

lemma proposals_ok (N : Network n v) (D : Scheme n b) (f : Place → Prop)
    (A : List (Event n b)) (hs : separate S) :
    separate (proposalList D f A S) ∧ (proposalList D f A S).place = S.place := by
  induction A generalizing S with
  | nil => exact ⟨hs,rfl⟩
  | cons e A ih =>
    obtain ⟨h,q⟩ := ih ((Proof.separation N D S hs).2.2.2 f e)
    refine ⟨h,q.trans ?_⟩
    rcases e with _ | (⟨i,j⟩ | (⟨i,g⟩ | ⟨i,a⟩))
    · rfl
    all_goals simp only [event]; split <;> rfl

lemma carry_ok (N : Network n v) (D : Scheme n b) (W : Script n b v)
    (a : Action n v) (hs : separate S) : separate (carry D W S a) := by
  cases a with
  | shift p q => exact (Proof.separation N D S hs).2.1 _ _
  | route i p q j => exact separate_board hs _ _ _
  | travel i p => exact (proposals_ok N D _ _ hs).1

lemma run_ok (N : Network n v) (D : Scheme n b) (W : Script n b v)
    (A : List (Action n v)) (hs : separate S) : separate (A.foldl (carry D W) S) := by
  induction A generalizing S with
  | nil => exact hs
  | cons a A ih => exact ih (carry_ok N D W a hs)

lemma dock (N : Network n v) (D : Scheme n b) (W : Script n b v)
    (i : Fin v) (p : Vertex v) (hs : separate S) (x : Fin n) :
    ((branch i p).foldl (carry D W) S).place x =
    if S.place x = (i.val,p.val) then stop p.val else S.place x := by
  have h := (proposals_ok N D (fun a => a = (i.val,p.val)) (W.proposals i p) hs).2
  simp only [branch,List.foldl_cons,List.foldl_nil,carry,relocate,h]

lemma assignment (D : Scheme n b) (W : Script n b v) (S : State n) (i : Fin v)
    (p q : Vertex v) :
    (List.ofFn (fun j => Action.route i p q j)).foldl (carry D W) S =
    assign i (fun j => if W.side i j then p else q) (List.ofFn fun j => j) S := by
  simp only [List.ofFn_eq_map,List.foldl_map,assign]
  rfl

lemma visit_step (N : Network n v) (D : Scheme n b) (W : Script n b v)
    (i : Fin v) (h : waiting v i.val S) :
    waiting v (i.val+1) ((visit N i).foldl (carry D W) S) := by
  refine ⟨run_ok N D W _ h.1,fun x => ?_⟩
  obtain ⟨a,ha,t⟩ := h.2 x
  have hp := N.older i
  unfold visit
  cases e : N.parents i with
  | single p =>
    rw [e] at hp
    have u : i.val < p.val := hp
    simp only [List.foldl_cons]
    rw [dock N D W _ _ (carry_ok N D W _ h.1)]
    simp only [carry,relocate,t]
    by_cases d : a.val = i.val
    · exact ⟨p,u,by simp [d]⟩
    · exact ⟨a,by omega,by simp [stop,d]⟩
  | pair p q =>
    rw [e] at hp
    have u : i.val < p.val := hp.1
    have w : i.val < q.val := hp.2.1
    have z : p.val ≠ q.val := fun k => hp.2.2 (Fin.ext k)
    simp only [List.foldl_append]
    rw [dock N D W _ _ (run_ok N D W _ (run_ok N D W _ h.1)),
      dock N D W _ _ (run_ok N D W _ h.1), assignment]
    obtain ⟨j,hj,hx⟩ := (Proof.representatives D S x).1.exists
    let σ := fun j => if W.side i j then p else q
    have hh : ∀ j, i.castSucc < σ j := by
      intro j
      unfold σ
      split
      · exact hp.1
      · exact hp.2.1
    rw [Proof.dispatch_all S i σ hh h.1 j x hj hx,t]
    by_cases d : a.val = i.val
    · cases y : W.side i j with
      | true => exact ⟨p,u,by simp [σ,y,d,stop,ne_of_gt u]⟩
      | false => exact ⟨q,w,by simp [σ,y,d,stop,Ne.symm z]⟩
    · exact ⟨a,by omega,by simp [stop,d]⟩

lemma ascend (N : Network n v) (D : Scheme n b) (W : Script n b v)
    (k : ℕ) (h : k ≤ v) :
    waiting v k ((List.ofFn (fun j : Fin k => Fin.castLE h j)).foldl
      (fun T i => (visit N i).foldl (carry D W) T) (start N)) := by
  induction k with
  | zero =>
    rw [List.ofFn_zero,List.foldl_nil]
    exact ⟨base_ok N,fun x => ⟨N.origin (N.sample x), Nat.zero_le _, rfl⟩⟩
  | succ k ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact visit_step N D W (Fin.castLE h (Fin.last k)) (ih (Nat.le_of_succ_le h))

/-- `thm:rootplace` Every finite realization of the increasing parent schedule delivers all tokens to the root. -/
theorem Proof.reaches_root {n b v : ℕ} (N : Network n v) (D : Scheme n b) (W : Script n b v) :
    separate (trace N D W) ∧ ∀ x, (trace N D W).place x = stop v := by
  have h : waiting v v (trace N D W) := by
    rw [trace,schedule,List.foldl_flatMap]
    exact ascend N D W v le_rfl
  refine ⟨h.1,fun x => ?_⟩
  obtain ⟨p,hp,e⟩ := h.2 x
  rwa [show p.val = v by omega] at e

end
end LinkedNetwork
