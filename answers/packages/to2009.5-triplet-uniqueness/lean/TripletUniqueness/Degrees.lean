module

public import TripletUniqueness.Defs

@[expose] public section
namespace TripletUniqueness
open scoped BigOperators

private theorem parent_card (F : Arcs) (v : Nat) :
    (parents F v).card = (F.filter (fun e => e.2 = v)).card := by
  unfold parents
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

private theorem child_card (F : Arcs) (v : Nat) :
    (children F v).card = (F.filter (fun e => e.1 = v)).card := by
  unfold children
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab

theorem sum_indegrees (N : Network)
    (h : ∀ e ∈ N.arcs, e.2 ∈ N.vertices) :
    ∑ v ∈ N.vertices, (parents N.arcs v).card = N.arcs.card := by
  simp only [parent_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (s := N.arcs) (t := N.vertices) h).symm

theorem sum_outdegrees (N : Network)
    (h : ∀ e ∈ N.arcs, e.1 ∈ N.vertices) :
    ∑ v ∈ N.vertices, (children N.arcs v).card = N.arcs.card := by
  simp only [child_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (s := N.arcs) (t := N.vertices) h).symm

private theorem sum_indicator (S : Taxa) (p : Nat → Prop) [DecidablePred p] :
    (∑ v ∈ S, if p v then (1 : Nat) else 0) = (S.filter p).card := by
  rw [← Finset.sum_filter]
  simp

/-- The exact binary degree identity holds on the literal graph, including a
single leaf and galls of any size. -/
theorem binary_degree_identity (X : Taxa) (N : Network) (hl : N.legal X) :
    N.vertices.card + 1 = 2*X.card + 2*(reticulations N).card := by
  rcases hl with ⟨_, hr, hx, hinj, harcs, _, hdeg⟩
  have hv (v : Nat) (hv : v ∈ N.vertices) :
      (children N.arcs v).card + 2*(if v ∈ X.image N.leaf then 1 else 0) +
        2*(if (parents N.arcs v).card = 2 then 1 else 0) =
      (parents N.arcs v).card + 1 + (if v = N.root then 1 else 0) := by
    have hd := hdeg v hv
    by_cases hroot : v=N.root
    · subst v
      simp only [ite_true] at hd ⊢
      have hi := congrArg Prod.fst hd.1
      have ho := congrArg Prod.snd hd.1
      dsimp at hi ho
      rw [hi, ho]
      by_cases h1 : X.card=1
      · simp [h1, hd.2.mpr h1]
      · simp [h1, mt hd.2.mp h1]
    · simp only [ite_eq_right hroot] at hd ⊢
      by_cases hleaf : v ∈ X.image N.leaf
      · simp only [ite_eq_left hleaf] at hd ⊢
        have hi := congrArg Prod.fst hd
        have ho := congrArg Prod.snd hd
        dsimp at hi ho
        rw [hi, ho]
        decide
      · simp only [ite_eq_right hleaf] at hd ⊢
        rcases hd with hd | hd
        all_goals
          have hi := congrArg Prod.fst hd
          have ho := congrArg Prod.snd hd
          dsimp at hi ho
          rw [hi, ho]
          decide
  have he := Finset.sum_congr (f := fun v => _) (g := fun v => _)
    (show N.vertices=N.vertices from rfl) hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator,
    Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [sum_outdegrees N (fun e he => (harcs e he).1), sum_indegrees N (fun e he => (harcs e he).2)] at he
  have hleaves : N.vertices.filter (fun v => v ∈ X.image N.leaf) = X.image N.leaf := by
    ext v
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hx h,h⟩⟩
  have hroot : N.vertices.filter (fun v => v=N.root) = {N.root} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact And.right
    · rintro rfl
      exact ⟨hr,rfl⟩
  rw [hleaves, Finset.card_image_of_injOn hinj, hroot, Finset.card_singleton, ← reticulations] at he
  change N.arcs.card + 2*X.card + 2*(reticulations N).card =
    N.arcs.card + N.vertices.card + 1 at he
  omega

/-- Branching excess is the budget contributed by the rooted exit hierarchy. -/
theorem reduced_size_of_exit_budget (X : Taxa) (k : Nat) (N : Network) (hl : N.legal X)
    {ι : Type*} (B : Finset ι) (exits rank : ι → Nat)
    (hexit : ∀ b ∈ B, 3 ≤ exits b) (hlevel : ∀ b ∈ B, rank b ≤ k)
    (hbudget : (∑ b ∈ B, (exits b-1)) ≤ X.card-1)
    (hcovers : (reticulations N).card ≤ ∑ b ∈ B, rank b) :
    N.vertices.card ≤ 2*X.card - 1 + k*(X.card-1) := by
  have hc : 2*B.card ≤ X.card-1 := by
    refine le_trans ?_ hbudget
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := B) (f := fun _ => 2)
      (fun b hb => show 2 ≤ exits b-1 by have h := hexit b hb; omega)
  have hb : (reticulations N).card ≤ k*B.card := by
    refine le_trans hcovers ?_
    simpa [mul_comm] using Finset.sum_le_sum (s := B) (g := fun _ => k) hlevel
  have hr : 2*(reticulations N).card ≤ k*(X.card-1) := by
    calc
      _ ≤ 2*(k*B.card) := Nat.mul_le_mul_left 2 hb
      _ = k*(2*B.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left k hc
  have hn : 0 < X.card := Finset.card_pos.mpr hl.1
  have h := binary_degree_identity X N hl
  omega

theorem generator_sides_bound (r c b a s : Nat) (hcr : c ≤ r)
    (hin : a = b+2*r) (hout : a = 2+2*b+(r-c)) (hs : s=a+c) :
    s + 2 = 3*r + 2*c ∧ s ≤ 5*r-2 := by
  omega

theorem triangle_choices (s : Taxa) : Fintype.card (↥s → Fin 3) = 3^s.card := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

end TripletUniqueness
