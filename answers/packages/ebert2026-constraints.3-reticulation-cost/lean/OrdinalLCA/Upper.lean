module

public import OrdinalLCA.ArcCount

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Routing

variable {n k : ℕ} {G : Setup n k} {a b : V G} {x y : Fin n}

def divide (s : ℕ) (v : Fin n) : Fin (n/s + 1) :=
  ⟨v.val / s, Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le)⟩

lemma width {s : ℕ} (hs : 0 < s) (E : Edges n) (f) (i : Fin (n/s + 1)) :
    (group ⟨E, divide s, f⟩ i).card ≤ s := by
  conv_rhs => rw [← Fintype.card_fin s, ← card_univ]
  refine card_le_card_of_injOn (fun v : Fin n => (⟨v.val % s, Nat.mod_lt v.val hs⟩ : Fin s))
    (fun _ _ => mem_univ _) ?_
  intro a ha b hb he
  have hq : a.val / s = b.val / s :=
    congrArg Fin.val ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hm : a.val % s = b.val % s := congrArg Fin.val he
  exact Fin.ext ((Nat.div_add_mod a.val s).symm.trans
    ((congrArg₂ (· + ·) (congrArg (s * ·) hq) hm).trans (Nat.div_add_mod b.val s)))

end Routing

open Routing

theorem block_upper {X P : Type} [Fintype X] [Fintype P] [Nonempty X] (Q : Problem X P)
    {n : ℕ} (E : Edges n) (label : X ↪ Fin n) (h : network Q E label) (s : ℕ) (hs : 0 < s) :
    feasible Q (blockBound (modelSize X P) s) := by
  obtain ⟨m, F, l, hm, hF, hd⟩ := small_network Q E label h
  obtain ⟨f, hf⟩ := setup F hF.1 hd (divide s)
  let G : Setup m (m/s + 1) := ⟨F, divide s, f⟩
  obtain ⟨e, he⟩ := ranked (tier G)
  obtain ⟨hmodel, hphy⟩ := routing_model e Q l hf hF he
  refine ⟨_, translate e, relabel e l, hmodel, hphy, (mass_cover e).trans ?_⟩
  refine (cover_size hf (width hs F f)).trans ?_
  unfold blockBound
  gcongr

end OrdinalLCA
