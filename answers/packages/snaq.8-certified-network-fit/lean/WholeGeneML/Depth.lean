module

public import WholeGeneML.Traverse

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {n v : ℕ} {P : Type}

lemma add_depth {A : Type} (L : List A) (f : A → Circuit P) (d : ℕ)
    (h : ∀ i ∈ L, (f i).depth ≤ d) : (addAll (L.map f)).depth ≤ d := by
  induction L with
  | nil => simp [addAll,Circuit.depth]
  | cons i L ih =>
    rw [List.map_cons,addAll,Circuit.depth]
    exact max_le (h _ (by simp)) (ih (fun j a => h j (by simp [a])))

lemma lifted_depth (c : Curve P) (d k r : ℕ) (h : ∀ j, (c j).depth ≤ r) :
    ∀ j, (liftMany k d c j).depth ≤ r := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro j
    simp [liftMany,liftOnce,Circuit.depth,ih]

lemma coefficients (B : Forest n → Circuit P) (k : ℕ) (F : Forest n)
    (r : ℕ) (h : ∀ G, G.length ≤ F.length → (B G).depth ≤ r) :
    ∀ j, (curve B k F j).depth ≤ r := by
  induction k generalizing F with
  | zero =>
    intro j
    rw [curve];split
    · exact h _ le_rfl
    · exact Nat.zero_le _
  | succ k ih =>
    intro j
    rw [curve];split
    · exact h _ le_rfl
    rw [Circuit.depth]
    refine add_depth _ _ _ (fun G e => ?_)
    have a := ((Proof.merger_count F).2 G e).1
    apply lifted_depth
    exact ih G fun K b => h K (by omega)

/-- `lem:drawdepth` A degree-d draw uses at most d extra tosses on a circuit path. -/
theorem Proof.draw_depth {P : Type} (i : P) (c : Curve P) (d r : ℕ)
    (h : ∀ j, (c j).depth ≤ r) : (draw i d c).depth ≤ d+r := by
  induction d generalizing c with
  | zero => simpa [draw] using h 0
  | succ d ih =>
    rw [draw,Circuit.depth]
    have l := ih c h
    have g := ih (fun j => c (j+1)) (fun j => h _)
    omega

lemma root_depth (T : Topology n) (k : ℕ) (F : Forest n) :
    (root (P := P) T k F).depth ≤ 0 := by
  induction k generalizing F with
  | zero => exact le_rfl
  | succ k ih =>
    rw [root];split
    · exact le_rfl
    rw [Circuit.depth]
    exact add_depth _ _ _ (fun G _ => ih G)

def weight (H : State n v) := ∑ p, (H p).length

lemma updated (H : State n v) (p : Vertex v) (F : Forest n) :
    weight (Function.update H p F) + (H p).length = weight H + F.length := by
  unfold weight
  rw [← sum_erase_add _ _ (mem_univ p),← sum_erase_add univ (fun p => (H p).length) (mem_univ p)]
  have a : ∑ q ∈ univ.erase p, (Function.update H p F q).length =
      ∑ q ∈ univ.erase p, (H q).length :=
    sum_congr rfl fun q h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [a,Function.update_self]
  omega

lemma push_weight (H : State n v) (p : Vertex v) (G : Forest n) :
    weight (push H p G) = weight H + G.length := by
  have u := updated H p (H p ++ G)
  rw [List.length_append] at u
  unfold push
  omega

lemma clear_weight (H : State n v) (i : Fin v) :
    weight (clear H i) + (H i.castSucc).length = weight H := by
  exact updated H i.castSucc []

lemma sample_weight (s : Fin n → Vertex v) : weight (initial s) = n := by
  have a (L : List (Fin n)) :
      ∑ p : Vertex v, (L.filter fun i => decide (s i = p)).length = L.length := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have b (p : Vertex v) : ((i::L).filter fun j => decide (s j = p)).length =
          (L.filter fun j => decide (s j = p)).length + if s i = p then 1 else 0 := by
        by_cases h : s i = p <;> simp [h]
      simp only [b,sum_add_distrib,ih,List.length_cons]
      simp
  simp [weight,initial,a]

lemma send_depth (d : Design v P) (i : Fin v) (p : Vertex v) (B : Continuation n v (Circuit P))
    (F : Forest n) (H : State n v) (r : ℕ)
    (h : ∀ K, weight K ≤ weight H + F.length → (B K).depth ≤ r) :
    (sendCode d i p B F H).depth ≤ rate F + r := by
  apply Proof.draw_depth
  apply coefficients
  exact fun G e => h _ (by rw [push_weight];omega)

lemma choose_bound (a b : ℕ) : a.choose 2 + b.choose 2 ≤ (a+b).choose 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,Nat.choose_succ_succ,Nat.choose_succ_succ (a+b),Nat.choose_one_right,
      Nat.choose_one_right]
    change a + a.choose 2 + b.choose 2 ≤ a+b+(a+b).choose 2
    omega

lemma route_depth (i : P) (B : Forest n → Forest n → Circuit P)
    (F L M : Forest n) (r : ℕ)
    (h : ∀ A C, A.length+C.length = F.length+L.length+M.length → (B A C).depth ≤ r) :
    (route (.draw i) B F L M).depth ≤ F.length+r := by
  induction F generalizing L M with
  | nil => simpa [route] using h L M (by simp)
  | cons a F ih =>
    rw [route,Circuit.depth,List.length_cons]
    simp only [List.length_cons] at h
    have l := ih (a::L) M (fun A C e => h A C (by simp only [List.length_cons] at e;omega))
    have m := ih L (a::M) (fun A C e => h A C (by simp only [List.length_cons] at e;omega))
    omega

lemma step_depth (N : Network v) (d : Design v P) (i : Fin v) (B : Continuation n v (Circuit P))
    (H : State n v) (r : ℕ) (h : ∀ K, weight K ≤ n → (B K).depth ≤ r) (t : weight H ≤ n) :
    (step N (fun j => Circuit.draw (d.inheritance j)) (sendCode d) i B H).depth ≤
      (n.choose 2 + n) + r := by
  have e := clear_weight H i
  have q : rate (H i.castSucc) ≤ n.choose 2 := Nat.choose_le_choose _ (by omega)
  simp only [step]
  cases N.parents i with
  | single p =>
    exact (send_depth _ _ _ _ _ _ r (fun K b => h K (by omega))).trans (by omega)
  | pair p z =>
    refine (route_depth _ _ _ _ _ (n.choose 2 + r) ?_).trans (by omega)
    intro A C l
    simp only [List.length_nil] at l
    have b : rate A + rate C ≤ n.choose 2 :=
      (choose_bound _ _).trans (Nat.choose_le_choose _ (by omega))
    refine (send_depth _ _ _ _ _ _ (rate C+r) ?_).trans (by omega)
    intro K u
    exact send_depth _ _ _ _ _ _ r (fun W j => h W (by omega))

/-- `thm:depth` A uniform depth allowance per locus depends on sample size and network size. -/
theorem Proof.topology_depth {P : Type} {n v : ℕ} (N : Network v) (d : Design v P)
    (s : Fin n → Vertex v) (T : Topology n) :
    (compile N d s T).depth ≤ v * (n.choose 2 + n) := by
  let m := n.choose 2 + n
  have a (l : List (Fin v)) (H : State n v) (b : weight H ≤ n) :
      (l.foldr (step N (fun j => Circuit.draw (d.inheritance j)) (sendCode d))
        (fun K => let F := K (Fin.last v)
                  root T F.length F) H).depth ≤ l.length*m := by
    induction l generalizing H with
    | nil =>
      rw [List.length_nil,zero_mul]
      exact root_depth _ _ _
    | cons i l ih =>
      rw [List.length_cons,Nat.succ_mul,add_comm]
      exact step_depth N d i _ H _ ih b
  simpa [schedule,m,compile] using a (schedule v) (initial s) (sample_weight s).le

end
end WholeGeneML
