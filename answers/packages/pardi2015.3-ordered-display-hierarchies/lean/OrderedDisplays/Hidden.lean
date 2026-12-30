module

public import OrderedDisplays.Independent
public import OrderedDisplays.Reconstruction
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Chain
variable {H K : Type} [Fintype H] [Fintype K] (P : Chain H) (Q : Chain K)

lemma mix_mean (f : H × K → ℝ) :
    (P.prod Q).mean f = ∑ i, P.prior i * Q.mean (fun j => f (i,j)) := by
  simp [mean,prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

lemma mix_pair (k : ℕ) (f g : H × K → ℝ) :
    (P.prod Q).pair k f g =
      ∑ i, ∑ j, P.prior i * P.jump k i j *
        Q.pair k (fun u => f (i,u)) (fun v => g (j,v)) := by
  simp only [pair,mean,advance,prod,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Chain

variable {L : Type} {t : Hierarchy L}

theorem experiment_properties (ht : Valid t) :
    (experiment t).chain.Stationary ∧ (experiment t).chain.invertible := by
  induction t with
  | leaf i => exact ⟨trivial_stationary,trivial_invertible⟩
  | fork p r a b ia ib =>
    obtain ⟨sa,ja⟩ := ia ht.left
    obtain ⟨sb,jb⟩ := ib ht.right
    rw [experiment]
    exact ⟨(binary_stationary ht.switch).prod (sa.prod sb),
      (binary_invertible ht.switch.ne).prod (ja.prod jb)⟩

lemma experiment_mem (t : Hierarchy L) (i : (experiment t).State) :
    (experiment t).output i ∈ labels t := by
  induction t with
  | leaf j => simp [experiment,labels]
  | fork p r a b ia ib =>
    revert i
    rw [experiment]
    intro i
    change (if i.1 then (experiment b).output i.2.2 else (experiment a).output i.2.1) ∈ _
    split
    · exact memR (ib _)
    · exact memL (ia _)

lemma labels_pos (t : Hierarchy L) : 0 < (labels t).length := by
  obtain ⟨i,hi⟩ := labels_nonempty t
  exact List.length_pos_of_mem hi

theorem experiment_size (t : Hierarchy L) :
    Fintype.card (experiment t).State = 2^((labels t).length - 1) := by
  induction t with
  | leaf i =>
    change Fintype.card Unit = _
    simp [labels]
  | fork p r a b ia ib =>
    have ha := labels_pos a
    have hb := labels_pos b
    have h : (labels a).length + (labels b).length - 1 =
        1 + ((labels a).length - 1 + ((labels b).length - 1)) := by omega
    change Fintype.card (Bool × (experiment a).State × (experiment b).State) = _
    simp only [labels,List.length_append,h,Fintype.card_prod,
      Fintype.card_bool,ia,ib,pow_add,pow_one]

namespace Experiment
variable [DecidableEq L] (A B : Experiment L)

def hit (x : L) (i : A.State) : ℝ := atom x (A.output i)

lemma hit_L (p r : ℝ) (x : L) :
    (fun j : A.State × B.State => (join p r A B).hit x (false,j)) =
      (fun j => A.hit x j.1 * (1 : B.State → ℝ) j.2) := by
  simp [hit]

lemma hit_R (p r : ℝ) (x : L) :
    (fun j : A.State × B.State => (join p r A B).hit x (true,j)) =
      (fun j => (1 : A.State → ℝ) j.1 * B.hit x j.2) := by
  simp [hit]

lemma join_mean (ha : A.chain.Stationary) (hb : B.chain.Stationary) (p r : ℝ) (x : L) :
    (join p r A B).chain.mean ((join p r A B).hit x) =
      p * A.chain.mean (A.hit x) + (1-p) * B.chain.mean (B.hit x) := by
  change ((binary p r).prod (A.chain.prod B.chain)).mean _ = _
  rw [Chain.mix_mean,Fintype.sum_bool,hit_L,hit_R,Chain.mean_prod,Chain.mean_prod,
    Chain.mean_one ha,Chain.mean_one hb]
  simp [binary,leftMass,add_comm]

lemma join_pair (ha : A.chain.Stationary) (hb : B.chain.Stationary)
    (p r : ℝ) (k : ℕ) (x y : L) :
    (join p r A B).chain.pair k ((join p r A B).hit x) ((join p r A B).hit y) =
      switchJoint p r k false false * A.chain.pair k (A.hit x) (A.hit y) +
      switchJoint p r k true true * B.chain.pair k (B.hit x) (B.hit y) +
      switchJoint p r k false true * A.chain.mean (A.hit x) * B.chain.mean (B.hit y) +
      switchJoint p r k true false * B.chain.mean (B.hit x) * A.chain.mean (A.hit y) := by
  change ((binary p r).prod (A.chain.prod B.chain)).pair k _ _ = _
  rw [Chain.mix_pair]
  simp only [Fintype.sum_bool,hit_L,hit_R,Chain.pair_prod,Chain.one_pair ha,Chain.one_pair hb,
    Chain.pair_one ha,Chain.pair_one hb,Chain.mean_one ha,Chain.mean_one hb,binary,switchJoint]
  ring

end Experiment

variable [DecidableEq L]

theorem marginal_experiment (ht : Valid t) (x : L) :
    (experiment t).chain.mean ((experiment t).hit x) = marginal x t := by
  induction t with
  | leaf i =>
    change trivialChain.mean (fun _ => atom x i) = _
    simp [atom,Chain.mean,trivialChain,marginal]
  | fork p r a b ia ib =>
    rw [experiment,Experiment.join_mean (ha := (experiment_properties ht.left).1)
      (hb := (experiment_properties ht.right).1),ia ht.left,ib ht.right,marginal]

theorem joint_experiment (ht : Valid t) (k : ℕ) (x y : L) :
    (experiment t).chain.pair k ((experiment t).hit x) ((experiment t).hit y) = joint k x y t := by
  induction t with
  | leaf i =>
    change trivialChain.pair k (fun _ => atom x i) (fun _ => atom y i) = _
    simp [atom,Chain.pair,Chain.mean,Chain.advance,trivialChain,joint]
    split_ifs <;> simp_all
  | fork p r a b ia ib =>
    rw [experiment,Experiment.join_pair (ha := (experiment_properties ht.left).1)
      (hb := (experiment_properties ht.right).1),ia ht.left,ib ht.right,
      marginal_experiment ht.left,marginal_experiment ht.left,
      marginal_experiment ht.right,marginal_experiment ht.right,joint]

end OrderedDisplays
