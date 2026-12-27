module

public import HybridBudget.Transfer
public import HybridBudget.Universal

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {A : Finset ℕ} {i : ℕ}

def limit (k n : ℕ) := min (n - 1) (k * ((n - 1) / 2))

lemma reduced_card (sub : A ⊆ X) (e : i ∈ A) :
    (reduced X A i).card + A.card = X.card + 1 := by
  rw [reduced,card_insert_of_notMem (fun z => (mem_sdiff.mp z).2 e)]
  have q := card_sdiff_add_card_eq_card sub
  omega

lemma limit_add {n m : ℕ} (sub : A ⊆ X) (e : i ∈ A) (k : ℕ) :
    min n (limit k (reduced X A i).card) + min m (limit k A.card) ≤ min (n+m) (limit k X.card) := by
  have eq := reduced_card sub e
  have pos := card_pos.mpr (show A.Nonempty from ⟨i,e⟩)
  have hn := card_pos.mpr (show (reduced X A i).Nonempty from ⟨i,reduced_in _ _ _⟩)
  have h := Nat.mul_le_mul_left k
    (show ((reduced X A i).card-1)/2 + (A.card-1)/2 ≤ (X.card-1)/2 by omega)
  rw [Nat.mul_add] at h
  unfold limit
  omega

noncomputable def projected (T : Table) (A : Finset ℕ) (i : ℕ) : Table :=
  (T.filter (fun t => ¬ (t.left ∈ A ∧ t.right ∈ A))).image (Triplet.rename (retract A i))

lemma projected_on (p : SNSet T A) (t : TableOn T X) (e : i ∈ A) :
    TableOn (projected T A i) (reduced X A i) := by
  intro u hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  exact p.distinct e (.inl (mem_filter.mp hw).1) (t _ (mem_filter.mp hw).1) (mem_filter.mp hw).2

lemma combine_projected {p q : ℕ} (t : TableOn T X) (hn : X.Nonempty) (e : i ∈ A)
    (outer : Feasible (reduced X A i) (projected T A i) k p)
    (inner : Feasible A (restrictTable T A) k q) : Feasible X T k (p+q) := by
  obtain ⟨N,L,g,b,c,d,_⟩ := to_raw outer
  obtain ⟨M,H,f,u,v,w,_⟩ := to_raw inner
  exact graft_raw e t hn g f (fun a y z => b _ (mem_image.mpr
    ⟨a,mem_filter.mpr ⟨y,z⟩,rfl⟩)) u c v d w

lemma normalize_model [Fintype V] (g : Real E ρ L X) (hn : X.Nonempty)
    (tab : TableOn T X) (h : Meets E L T) (cap : Cap E k) :
    Feasible X T k (min (mass E) (limit k X.card)) := by
  induction eq : mass E using Nat.strong_induction_on generalizing E X T with
  | ind n ih =>
    by_cases small : X.card < 3
    · exact (vacuous (fun t e => small.not_ge (valid_three (tab t e))) hn).mono
        (Nat.zero_le _) (Nat.zero_le _)
    by_cases low : mass E ≤ k
    · have c := Nat.le_mul_of_pos_right k (show 0 < (X.card-1)/2 by omega)
      unfold limit
      by_cases l : mass E ≤ X.card - 1
      · exact realize g hn tab h cap (by omega)
      exact (universalLinear tab hn).mono (by omega) (by omega)
    obtain ⟨z,d,⟨a,ja,ain⟩,b,jb,bout⟩ := separating_cut g.toFrame cap (lt_of_not_ge low)
    obtain ⟨R,s⟩ := exists_sel E
    let A := cluster E L z X
    let I := Interior E z
    let O := fun v => ¬ I v
    have sl := (smaller s I jb bout).trans_eq eq
    have sr := (smaller s O ja (not_not.mpr ain)).trans_eq eq
    have inside := g.fixed s I
    have outside := g.fixed s O
    by_cases an : A.Nonempty
    · obtain ⟨i,e⟩ := an
      have sub : A ⊆ X := fun _ u => (mem_cluster.mp u).1
      have seen : Meets (Fixed E R I) L (restrictTable T A) := by
        intro t ht
        obtain ⟨q,l,_,o,_⟩ := mem_restrict.mp ht
        exact d.1.fixed_inside g.toFrame s (mem_cluster.mp l).2 (mem_cluster.mp o).2 (h t q)
      have projected_seen : Meets (Fixed E R O) L (projected T A i) := by
        intro t ht
        obtain ⟨q,z,rfl⟩ := mem_image.mp ht
        obtain ⟨m,p⟩ := mem_filter.mp z
        exact d.1.fixed_projection g.toFrame s e (tab q m) p (h q m)
      have l := ih _ sl (inside.restrict sub) ⟨i,e⟩ (restricted _ _) seen
        (cap.sub (fixed_sub _ _)) rfl
      have r := ih _ sr (outside.restrict (reduced_sub sub e)) ⟨i,reduced_in _ _ _⟩
        (projected_on (d.1.sn g.toFrame tab h) tab e) projected_seen (cap.sub (fixed_sub _ _)) rfl
      refine (combine_projected tab hn e r l).mono le_rfl ?_
      rw [← eq,← mass_split s I,add_comm (mass (Fixed E R I))]
      exact limit_add sub e k
    have seen : Meets (Fixed E R O) L T := by
      intro t ht
      exact d.1.fixed_outside g.toFrame s
        (fun q => an ⟨t.left,mem_cluster.mpr ⟨(tab t ht).1,q.1⟩⟩) (h t ht)
    exact (ih _ sr outside hn tab seen (cap.sub (fixed_sub _ _)) rfl).mono le_rfl
      (min_le_min sr.le le_rfl)

theorem linearBudget {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T k r → Feasible X T k (min r (X.card - 1)) := by
  intro f
  obtain ⟨N,L,g,b,c,d,_⟩ := to_raw f
  exact (normalize_model g hne hT b c).mono le_rfl (min_le_min d (min_le_left _ _))

theorem normalizedBudget {X : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hne : X.Nonempty) :
    Feasible X T k r → Feasible X T k (min r (k * ((X.card - 1) / 2))) := by
  intro f
  obtain ⟨N,L,g,b,c,d,_⟩ := to_raw f
  exact (normalize_model g hne hT b c).mono le_rfl (min_le_min d (min_le_right _ _))

end HybridBudget
