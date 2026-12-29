module
public import StackOrientation.Build
import StackOrientation.Cut
@[expose] public noncomputable section
namespace StackOrientation
open Finset

theorem rank_mono {G : Graph} (gc : ConnectedOn G G.vertices)
    (U : Finset ℕ) (h : U ⊆ G.vertices) (ne : U.Nonempty) :
    cycleRank G U ≤ cycleRank G G.vertices := by
  by_cases eq : U = G.vertices
  · rw [eq]
  obtain ⟨u,hu,v,hv,nu,e⟩ := gc.2 U h ne eq
  have sub : insert v U ⊆ G.vertices := insert_subset hv h
  apply le_trans _ (rank_mono gc (insert v U) sub (insert_nonempty ..))
  let F := fun B : Finset ℕ => G.edges.filter fun a => a.1 ∈ B ∧ a.2 ∈ B
  have lt : F U ⊂ F (insert v U) := by
    refine ⟨?_,?_⟩
    · intro a ha
      obtain ⟨m,x,y⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨m,mem_insert_of_mem x,mem_insert_of_mem y⟩
    intro bad
    have q : edge u v ∈ F (insert v U) := by
      apply mem_filter.mpr
      refine ⟨e,?_⟩
      rcases edge_cases u v with a|a <;> simp [a,hu]
    have r := (mem_filter.mp (bad q)).2
    rcases edge_cases u v with a|a <;> simp [a,nu] at r
  change (F U).card + 1 - U.card ≤ (F (insert v U)).card + 1 - (insert v U).card
  rw [card_insert_of_notMem nu]
  have := card_lt_card lt
  omega
termination_by G.vertices.card - U.card
decreasing_by
  have := card_le_card sub
  rw [card_insert_of_notMem nu] at this ⊢
  omega

variable {n : ℕ} {A : Finset Arc}

theorem Pattern.rank_at (p : Pattern n A) (k : ℕ) (hk : 2 ≤ k) :
    cycleRank (base n A) (Icc 1 k) =
      (∑ v ∈ Icc 1 k, (parents A v).card) - k := by
  let G := base n A
  set B := Icc 1 k
  let F := A.filter fun a => a.2 ∈ B
  let E := G.edges.filter fun a => a.1 ∈ B ∧ a.2 ∈ B
  have m : (0,1) ∈ F := by simp [F,B,p.start]; omega
  have l : (0,2) ∈ F := by simp [F,B,p.start,hk]
  have eq : E = insert (1,2) ((F.erase (0,1)).erase (0,2)) := by
    ext ⟨u,v⟩
    simp only [E,G,base,mem_filter,mem_insert,Prod.mk.injEq,Ne,F,mem_erase,B,mem_Icc]
    have gt : (u,v) ∈ A → u < v := fun a => (p.rise _ a).1
    by_cases z : u = 0
    · simp [z,p.start]; omega
    grind
  have f : F.card = ∑ v ∈ B, (parents A v).card := by
    simp_rw [par_card]
    have a := collect_by A B Prod.snd (fun _ => 1)
    simpa [F] using a.symm
  have miss : (1,2) ∉ (F.erase (0,1)).erase (0,2) := by simp [F,p.gap]
  have bound := card_erase_add_one m
  have dec := card_erase_add_one (show (0,2) ∈ F.erase (0,1) by simp [l])
  change E.card + 1 - B.card = _
  rw [eq,card_insert_of_notMem miss,←f]
  have sz : B.card = k := by simp [B,Nat.card_Icc]
  omega

end StackOrientation
