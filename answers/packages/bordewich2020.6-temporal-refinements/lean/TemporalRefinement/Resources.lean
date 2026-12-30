module

public import TemporalRefinement.Tape
public import TemporalRefinement.Cost

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}


theorem pow_prim : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem search_prim : Primrec₂ searchNodes := by
  have h : Primrec₂ (fun b : ℕ => fun p : ℕ × ℕ => 1 + b * p.2) :=
    (Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp .fst (Primrec.snd.comp .snd))).to₂
  apply (Primrec.nat_rec (Primrec.const 1) h).of_eq
  intro a b
  induction b with
  | zero => simp [searchNodes]
  | succ b ih =>
    rw [searchNodes,← ih]

theorem chart_prim : Primrec chartBound := by
  have h0 : Primrec (fun i : ℕ => 5*i) := Primrec.nat_mul.comp (.const _) .id
  exact Primrec.nat_add.comp h0 (Primrec.nat_mul.comp (.const _) (pow_prim.comp h0 (.const _)))

theorem fanout_prim : Primrec rankFanout :=
  Primrec.nat_mul.comp chart_prim (Primrec.nat_mul.comp (.const _) (Primrec.nat_add.comp .id (.const _)))

theorem trial_prim : Primrec trialBound :=
  pow_prim.comp (pow_prim.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) chart_prim) (.const _))
    (Primrec.nat_add.comp .id (.const _))) (.const _)

theorem work_prim : Primrec workBound :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp .id (.const _)) (search_prim.comp fanout_prim .id)

theorem factor_computable (c : ℕ) : Computable (factor c) :=
  (pow_prim.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp work_prim (.const _))
    (Primrec.nat_add.comp trial_prim (.const _))) (.const c)).to_comp

theorem input_length (P : Profile) (k : ℕ) : P.taxa.card ≤ (encode P k).length := by
  have aux (xs : List ℕ) : xs.length ≤ (xs.flatMap encNat).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      have he : 1 ≤ (encNat a).length := by simp [encNat];omega
      omega
  have h := aux (P.taxa.toList.mergeSort (· ≤ ·))
  rw [List.length_mergeSort,length_toList] at h
  simp only [encode,encNums,encList,List.length_append]
  omega

theorem resources_le (m : Bool) (P : Profile) (k j c : ℕ) (hj : k ≤ j) :
    resources m P k ^ c ≤ factor c j * ((encode P k).length + 1)^(2*c) := by
  have hn := input_length P k
  have h : workload m P k ≤ (encode P k).length * workBound j :=
    (rank_work m P k).trans (Nat.mul_le_mul hn (work_mono hj))
  have h' : workload m P k + 1 ≤ (workBound j + 1) * ((encode P k).length + 1) := by
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm (workBound j)]
    omega
  have hv := Nat.mul_le_mul h' (Nat.add_le_add_right (trialBound_mono hj) 1)
  unfold resources factor
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hv) _).trans ?_
  rw [Nat.mul_comm (workBound j + 1),Nat.mul_assoc ((encode P k).length+1),
    Nat.mul_comm ((encode P k).length+1),Nat.mul_assoc,← Nat.pow_two,Nat.mul_pow,Nat.pow_mul]


theorem simulation_more (M : Machine) {n l i : ℕ} {L R : List (Option Bool)} {v : Option Bool}
    {out : Bool × List Bool} (h : simulate M n i L v R = some out) (hle : n ≤ l) :
    simulate M l i L v R = some out := by
  induction n generalizing l i L R v with
  | zero => simp [simulate] at h
  | succ n ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [simulate] at h ⊢
      split at h
      · exact h
      · exact ih h (by omega)
      exact ih h (by omega)

theorem tape_execution {M : Machine} {l n : ℕ} (hp : good P)
    (hi : Implements m M P k n) (hle : n ≤ l) : FindsIn m M P k l := by
  obtain ⟨ans,out,hr,ha,ho⟩ := hi
  refine ⟨ans,out,simulation_more _ hr hle,ha.trans (optimal_exists hp),?_⟩
  intro he
  obtain ⟨s,G,hs,hg,heq⟩ := ho he
  obtain ⟨hv,hd,hk,hmin⟩ := optimal_network hp hs hg
  exact ⟨G,hv,hd,hk,hmin,heq⟩

theorem tape_bound (m : Bool) (compile : Compiles m) (parameter : Profile → ℕ → ℕ)
    (hle : ∀ P k, k ≤ parameter P k) : FPTBuild m parameter := by
  obtain ⟨M,c,hM,hc⟩ := compile
  exact ⟨M,factor c,2*c,hM,factor_computable c,fun P k hp =>
    tape_execution hp (hc P k hp) (resources_le m P k _ _ (hle P k))⟩

theorem binary_oracle (m : Bool) (compile : Compiles m) : FPTOn m (fun P _ => allBinary P) := by
  obtain ⟨M,f,c,hM,hf,h⟩ := tape_bound m compile (fun _ k => k) (fun _ _ => le_refl _)
  exact ⟨M,f,c,hM,hf,fun P k hp _ => h P k hp⟩

theorem fpt_resolutions (m : Bool) (compile : Compiles m) :
    FPTBuild m (fun P k => k + resolutionBound P) := by
  exact tape_bound m compile _ (fun _ _ => Nat.le_add_right _ _)

theorem fpt_depth (m : Bool) (compile : Compiles m) :
    FPTBuild m (fun P k => k + maxDegree P + maxDepth P) := by
  exact tape_bound m compile _ (fun _ _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end TemporalRefinement
