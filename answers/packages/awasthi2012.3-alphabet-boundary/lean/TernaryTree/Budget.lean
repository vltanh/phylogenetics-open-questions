module
public import TernaryTree.Route
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem channel {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (t f bad changes : Family) (d root : Block)
    (ht : Tree t) (hf : Tree f) (bf : bad ⊆ f) (red : Plan t f bad)
    (ct : changes ⊆ t) (separates : ∀ x ∈ d, ∀ y, y ∉ d →
      ∃ u ∈ changes, (x ∈ u ∧ y ∉ u) ∨ (y ∈ u ∧ x ∉ u))
    (non : ∀ a ∈ f, a.Nonempty) (r : root ∈ f) (sing : ∀ x ∈ root, {x} ∈ f)
    (bags : B → Finset P) (node : B → Block) (inj : Function.Injective node)
    (allNodes : ∀ b, node b ∈ f) (tag : P → ℕ ⊕ Block)
    (inc : ∀ b, ∀ p ∈ bags b, Incident f (node b) (tag p))
    (term colour : Finset P) (sub : colour ⊆ term)
    (coding : ∀ p ∈ term, ∃ x ∈ root, tag p = .inl x ∧ (x ∈ d ↔ p ∈ colour)) :
    ∃ side : Finset P, Least bags term colour side ∧
      cost bags side ≤ bad.card + 2*changes.card := by
  obtain ⟨m,subm,bnd,hit⟩ := palette t f bad ht hf bf (switch t f bad ht hf red)
    d changes ct separates
  obtain ⟨side,least⟩ := least_exists bags term colour sub
  exact ⟨side,least,(price f m d root hf non r subm hit sing bags node inj allNodes tag inc
    term colour side least coding).trans bnd⟩

theorem obstruction_budget {I : Type} [DecidableEq I] (bad removed : Finset I)
    (n q : ℕ) (packs : Fin n → Finset I)
    (size : ∀ i, (packs i).card ≤ 3)
    (cover : removed = univ.biUnion packs)
    (dis : ∀ i j, i ≠ j → Disjoint (packs i) (packs j))
    (hit : ∀ i, ∃ x ∈ packs i, x ∈ bad) (cap : bad.card ≤ q) :
    removed.card ≤ 3*q := by
  choose a mem exc using hit
  have inj : Function.Injective a := by
    intro i j eq
    by_contra h
    exact disjoint_left.mp (dis i j h) (mem i) (eq.symm ▸ mem j)
  have bound : univ.image a ⊆ bad := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact exc i
  have l := (card_le_card bound).trans cap
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at l
  rw [cover]
  apply card_biUnion_le.trans
  apply (sum_le_sum (s := univ) (fun i _ => size i)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

theorem quadratic {I : Type} [Fintype I] (b q extra removed h c : ℕ)
    (dist count : I → ℕ) (del : removed ≤ 3*q) (scope : h ≤ 2*removed + q + extra)
    (total : ∑ i, dist i ≤ 2*h) (tube : ∀ i, count i ≤ 2*q + 2*h)
    (build : c ≤ b + ∑ i, dist i * count i) :
    c ≤ b + 2*(7*q+extra)*(2*q+2*(7*q+extra)) ∧
      (extra = 0 → c ≤ b + 224*q^2) := by
  have hd : h ≤ 7*q+extra := by omega
  have hc : c ≤ b + 2*(7*q+extra)*(2*q+2*(7*q+extra)) := by
    apply build.trans
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ i, dist i * (2*q+2*(7*q+extra)) := by
        apply sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left _ ((tube i).trans (by omega))
      _ ≤ _ := by
        rw [← sum_mul]
        exact Nat.mul_le_mul_right _ (total.trans (by omega))
  refine ⟨hc,fun h0 => ?_⟩
  rw [h0] at hc
  convert hc using 1
  ring

theorem projection {I : Type} [Fintype I] (opt length : ℕ)
    (price : I → ℕ) (span : ∀ i, opt ≤ price i) (add : ∑ i, price i = length) :
    Fintype.card I * opt ≤ length := by
  simpa [add] using (sum_le_sum (s := univ) (fun i _ => span i))

theorem replication (b q t opt : ℕ) (lower : t*(b+q) ≤ opt) (upper : opt ≤ t*(b+q)) :
    opt = t*b + t*q := by rw [← Nat.mul_add]; exact le_antisymm upper lower

theorem threshold (b q t opt answer slack : ℕ) (h : opt = t*b + t*q) (feas : opt ≤ answer)
    (small : slack < t) (yes : q = 0 → answer ≤ t*b + slack) :
    answer < t*b + t ↔ q = 0 := by
  constructor
  · intro p
    by_contra n
    have g := Nat.mul_le_mul_left t (show 1 ≤ q by omega)
    omega
  intro z
  exact (yes z).trans_lt (by omega)

theorem amplify (n c k : ℕ) (hn : 0 < n) (hk : 0 < k) (slack : ℕ)
    (bound : slack^k ≤ c * ((c+1)*n^(k-1))^(k-1)*n^(k-1)) :
    slack < (c+1)*n^(k-1) := by
  by_contra! big
  have high := (Nat.pow_le_pow_left big k).trans bound
  have ht : 0 < (c+1)*n^(k-1) := Nat.mul_pos (Nat.succ_pos _) (pow_pos hn _)
  have small : c*((c+1)*n^(k-1))^(k-1)*n^(k-1) < ((c+1)*n^(k-1))^k := by
    have aux (a : ℕ) : a^k = a^(k-1)*a := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [aux]
    let t := (c+1)*n^(k-1)
    have u : 0 < t^(k-1)*n^(k-1) := Nat.mul_pos (pow_pos ht _) (pow_pos hn _)
    change c*t^(k-1)*n^(k-1) < t^(k-1)*((c+1)*n^(k-1))
    nlinarith
  exact small.not_ge high

end TernaryTree
