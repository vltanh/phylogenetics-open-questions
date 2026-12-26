module

public import OrdinalLCA.TableDefs
public import OrdinalLCA.Finite

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Encoding

abbrev Point (T : ℕ) := Fin (2*T+1)
abbrev Code (X : Type) (T : ℕ) :=
  Point T × (X → Point T) × (Fin (3*T) → Point T × Point T)

variable {X P : Type} {n m T : ℕ}

def records (c : Code X T) (E : Edges n) (label : X ↪ Fin n) : Prop :=
  c.1.val = n ∧ (∀ x, (c.2.1 x).val = (label x).val) ∧
    ∀ u v, E u v = true ↔ ∃ i, (c.2.2 i).1.val = u.val ∧ (c.2.2 i).2.val = v.val

lemma entries (E : Edges n) (hn : n ≤ 2*T) (ht : branchMass E ≤ T) :
    ∃ f : Fin (3*T) → Point T × Point T,
      ∀ u v, E u v = true ↔ ∃ i, (f i).1.val = u.val ∧ (f i).2.val = v.val := by
  let S := univ.sigma (fun v : Fin n => univ.filter (fun u : Fin n => E u v = true))
  have hc : Fintype.card S ≤ Fintype.card (Fin (3*T)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have h : S.card ≤ ∑ v, ((indegree E v - 1) + 1) := by
      unfold S
      rw [card_sigma]
      refine sum_le_sum fun v _ => ?_
      change indegree E v ≤ indegree E v - 1 + 1
      omega
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    unfold branchMass at ht
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let pt := Fin.castLEEmb (hn.trans (Nat.le_succ _))
  let pair := fun p : S => (pt p.val.2, pt p.val.1)
  let pad : Point T := ⟨n, Nat.lt_succ_of_le hn⟩
  refine ⟨Function.extend e pair (fun _ => (pad,pad)), fun u v => ?_⟩
  constructor
  · intro h
    let p : S := ⟨⟨v, u⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
    exact ⟨e p, by rw [e.injective.extend_apply]; exact ⟨rfl, rfl⟩⟩
  rintro ⟨i, hi, hj⟩
  by_cases he : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := he
    rw [e.injective.extend_apply] at hi hj
    rw [← show p.val.2 = u from Fin.ext hi, ← show p.val.1 = v from Fin.ext hj]
    exact (mem_filter.mp (mem_sigma.mp p.property).2).2
  rw [Function.extend_apply' _ _ _ he] at hi
  exact False.elim (u.isLt.ne' hi)

lemma exists_code [Fintype X] (Q : Problem X P) (budget : ℕ) (h : feasible Q budget) :
    ∃ c : Code X (Fintype.card X + budget), ∃ (n : ℕ) (E : Edges n) (label : X ↪ Fin n),
      network Q E label ∧ records c E label := by
  obtain ⟨n, E, label, h, hg, hb⟩ := h
  have hn : n ≤ 2*(Fintype.card X + budget) := by
    have := phylo_order Q E label h hg
    omega
  obtain ⟨f, hf⟩ := entries E hn (hb.trans (Nat.le_add_left _ _))
  exact ⟨(⟨n, Nat.lt_succ_of_le hn⟩, (Fin.castLEEmb (hn.trans (Nat.le_succ _))) ∘ label, f),
    n, E, label, h, rfl, fun x => rfl, hf⟩

lemma inherit {c : Code X T} (Q : Problem X P) {E : Edges n} {G : Edges m}
    {l : X ↪ Fin n} {k : X ↪ Fin m} (h : records c E l) (g : records c G k)
    (hg : network Q G k) : network Q E l := by
  obtain rfl := h.1.symm.trans g.1
  have he : E = G := by
    funext u v
    exact Bool.eq_iff_iff.mpr ((h.2.2 u v).trans (g.2.2 u v).symm)
  have hl : l = k := Function.Embedding.ext fun x => Fin.ext ((h.2.1 x).symm.trans (g.2.1 x))
  rwa [he, hl]

end Encoding

open Encoding

theorem cost_entropy {X P J : Type} [Fintype X] [Fintype J] (F : J → Problem X P)
    (budget : ℕ) (h : ∀ j, feasible (F j) budget)
    (hd : ∀ j k n (E : Edges n) (l : X ↪ Fin n), network (F j) E l → network (F k) E l → j = k) :
    Fintype.card J ≤ entropyBound (Fintype.card X) budget := by
  choose c hc using fun j => exists_code (F j) budget (h j)
  have hi : Function.Injective c := by
    intro j k he
    obtain ⟨n, E, l, hj, hj'⟩ := hc j
    obtain ⟨m, G, g, hk, hk'⟩ := hc k
    exact hd j k n E l hj (inherit _ (he ▸ hj') hk' hk)
  refine (Fintype.card_le_of_injective c hi).trans_eq ?_
  simp only [Code, Point, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, entropyBound]
  rw [← sq, ← pow_mul, ← pow_add, ← pow_succ']
  congr 1
  omega

end OrdinalLCA
