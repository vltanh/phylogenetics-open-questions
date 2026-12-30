module

public import CuttableEncoding.Select

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Tableau

variable {k M n : ℕ}

lemma batch (hM : 0 < M) (j : ℕ) (hn : n+j ≤ M*M) (p : Table k) :
    ∃ q : Table k, (budget k + j) * (leftOver (2*M) M (n+j) q).card ≤
      budget k * (leftOver (2*M) M n p).card := by
  induction j with
  | zero => exact ⟨p,le_rfl⟩
  | succ j ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    obtain ⟨r,hr⟩ := one_step (n := n+j) hM (by omega) q
    dsimp only at hr
    have hle := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) hr) (budget_pos k)
    refine ⟨r,?_⟩
    rw [←Nat.add_assoc n j,Nat.add_mul,Nat.succ_mul j]
    rw [Nat.add_mul] at hq
    have h := Nat.mul_le_mul_left j hle
    omega

lemma halves (hM : 0 < M) (j : ℕ) (hn : j * budget k ≤ M*M) (p : Table k) :
    ∃ q : Table k, 2^j * (leftOver (2*M) M (j * budget k) q).card ≤
      (leftOver (2*M) M 0 p).card := by
  induction j with
  | zero => exact ⟨p,by simp⟩
  | succ j ih =>
    rw [Nat.succ_mul j] at hn ⊢
    obtain ⟨q,hq⟩ := ih (by omega)
    obtain ⟨r,hr⟩ := batch hM (budget k) hn q
    rw [← Nat.mul_two,Nat.mul_assoc] at hr
    have le := Nat.le_of_mul_le_mul_left hr (budget_pos k)
    refine ⟨r,?_⟩
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ le).trans hq

lemma universal_table (k : ℕ) :
    ∃ (d : ℕ) (p : Table k), ∀ x y : Word d k,
      ∃ t u : ℕ, t+u < d ∧ row p (extend x) u t = row p (extend y) u t := by
  let M := (4*k+1) * budget k
  have hR := budget_pos k
  have hM : 0 < M := Nat.mul_pos (by omega) hR
  let j := 4*k*M
  have enough : (j+1) * budget k ≤ M*M := by
    calc
      _ ≤ (4*k*M+M) * budget k := Nat.mul_le_mul_right _ (by omega)
      _ = M*M := by unfold M; ring
  let p : Table k := fun _ _ => Equiv.refl _
  obtain ⟨q,hq⟩ := halves hM (j+1) enough p
  have count : Fintype.card (Word (2*M) k × Word (2*M) k) = 2 ^ j := by
    simp only [Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]
    congr 1
    unfold j
    ring
  have size := hq.trans (Finset.card_le_univ _)
  rw [count,pow_succ] at size
  have pos : 0 < 2^j := pow_pos (by decide) _
  have none : (leftOver (2*M) M ((j+1)*budget k) q).card = 0 := by
    by_contra! h
    have le := Nat.le_mul_of_pos_right (2^j*2) (Nat.pos_of_ne_zero h)
    omega
  refine ⟨2*M,q,fun x y => ?_⟩
  by_contra! h
  have stuck : (x,y) ∈ leftOver (2*M) M ((j+1)*budget k) q :=
    mem_leftOver.mpr (fun r i hi _ => h i r (by omega))
  have := Finset.card_pos.mpr ⟨_,stuck⟩
  omega

def Mixer {d : ℕ} (f : Word d k ≃ Word d k) :=
  ∀ x y : Word d k, ∃ (t u : ℕ) (a b : Word d k), t + u < d ∧
    (∀ i : Fin d, t ≤ i.val → a i = x i) ∧
    (∀ i : Fin d, u ≤ i.val → f b i = y i) ∧
    (∀ i : Fin d, i.val ≤ t + u → a i = b i)

lemma exists_mixer (k : ℕ) : ∃ (d : ℕ) (f : Word d k ≃ Word d k), Mixer f := by
  obtain ⟨d,p,hp⟩ := universal_table k
  let f := changeSide p d
  refine ⟨d,f,fun x y => ?_⟩
  obtain ⟨t,u,htu,eq⟩ := hp x (f.symm y)
  obtain ⟨a,b,ha,hb,hab⟩ := splice htu eq
  refine ⟨t,u,a,b,htu,ha,fun i hi => ?_,hab⟩
  exact (hb i hi).trans (congrFun (f.apply_symm_apply y) i)

end Tableau

end CuttableEncodingProof
