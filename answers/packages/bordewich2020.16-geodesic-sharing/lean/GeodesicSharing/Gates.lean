module
public import GeodesicSharing.Exterior
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {v c u b x : V} {t i j k l : ℕ}

theorem Oct.within (o : Oct D v c) (a : i ∈ c) :
    ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ c = {i,j,k,l} := by
  have h : (c.erase i).card = 3 := by rw [card_erase_of_mem a,o.2.1]
  obtain ⟨j,k,l,u,w,z,e⟩ := card_eq_three.mp h
  have m : i ∉ ({j,k,l} : V) := e ▸ notMem_erase i c
  simp only [mem_insert,mem_singleton,not_or] at m
  exact ⟨j,k,l,m.1,m.2.1,m.2.2,u,w,z,by rw [← e,insert_erase a]⟩

theorem Oct.exterior (o : Oct D v c) (h : Coherent D v) (mi : i ∈ c)
    (mt : t ∈ D.coords) (out : t ∉ c) :
    (∃ x ∈ D.X, t ∉ delta x v ∧ i ∈ delta x v) ∧
    ∀ x ∈ D.X, ∀ y ∈ D.X, t ∈ delta x v → t ∈ delta y v → (i ∈ x ↔ i ∈ y) := by
  obtain ⟨j,k,l,ij,ik,il,jk,jl,kl,e⟩ := o.within mi
  have mj : j ∈ c := by simp [e]
  have mk : k ∈ c := by simp [e]
  have ml : l ∈ c := by simp [e]
  obtain ⟨yes,no⟩ := hexagon _ _ i j k l
    (o.sides h e mt out ij ik il)
    (o.sides h (by rw [e,insert_comm]) mt out ij.symm jk jl)
    (o.sides h (by rw [e,insert_comm j k,insert_comm i k]) mt out ik.symm jk.symm kl)
    (o.sides h (by rw [e,show ({k,l} : V) = {l,k} from pair_swap ..,insert_comm j l,
      insert_comm i l]) mt out il.symm jl.symm kl.symm)
    (o.present t mi mj ij) (o.present t mi mk ik) (o.present t mi ml il)
    (o.present t mj mk jk) (o.present t mj ml jl) (o.present t mk ml kl)
    (rule o.1 mt (by simp) mi mj mk ml ij ik il jk jl kl)
    (rule o.1 mt (by simp) mi mk mj ml ik ij il jk.symm kl jl)
    (rule o.1 mt (by simp) mi ml mj mk il ij ik jl.symm kl.symm jk)
    (rule o.1 mt (by simp) mi mj mk ml ij ik il jk jl kl)
    (rule o.1 mt (by simp) mi mk mj ml ik ij il jk.symm kl jl)
    (rule o.1 mt (by simp) mi ml mj mk il ij ik jl.symm kl.symm jk)
  constructor
  · rcases yes with ⟨x,m,b,w⟩|⟨x,m,b,w⟩|⟨x,m,b,w⟩ <;>
      exact ⟨x,m,fun a => b.mp a, (mem_inter.mp
        (show i ∈ delta x v ∩ c from by rw [w];simp)).1⟩
  have aux (x) (m : x ∈ D.X) (p : t ∈ delta x v) :
      let J := Seen D v c t True
      (i ∈ delta x v → J {i,j} ∨ J {i,k} ∨ J {i,l}) ∧
      (i ∉ delta x v → J {j,k} ∨ J {j,l} ∨ J {k,l}) := by
    have a : Seen D v c t True (delta x v ∩ c) := ⟨x,m,iff_true_intro p,rfl⟩
    have z : i ∈ delta x v ∩ c ↔ i ∈ delta x v := by simp [mi]
    rcases gate_cases e inter_subset_right (o.2.2.1 x m) with g|g|g|g|g|g <;>
      rw [g] at a z <;> simp only [mem_insert,mem_singleton] at z <;> grind
  intro x m y n a b
  have xx := aux x m a
  have yy := aux y n b
  simp only [mem_delta] at xx yy
  grind

theorem Oct.full (o : Oct D v c) (mi : i ∈ c) (mt : t ∈ c) (ne : i ≠ t)
    (u : V) : ∃ x ∈ D.X, ∃ y ∈ D.X, t ∈ delta x u ∧ t ∈ delta y u ∧ ¬(i ∈ x ↔ i ∈ y) := by
  have sub : ({i,t} : V) ⊆ c := insert_subset mi (singleton_subset_iff.mpr mt)
  have card : (c \ {i,t}).card = 2 := by rw [card_sdiff_of_subset sub,o.2.1,card_pair ne]
  obtain ⟨a,b,k,w⟩ := card_eq_two.mp card
  have l := mem_sdiff.mp (show a ∈ c \ {i,t} from by rw [w];simp)
  have r := mem_sdiff.mp (show b ∈ c \ {i,t} from by rw [w];simp)
  simp only [mem_insert,mem_singleton,not_or] at l r
  have g {A : V} (s : A ⊆ c) (h : A.card = 2) :
      ∃ x ∈ D.X, (t ∈ delta x v ↔ t ∈ A) ∧ (i ∈ delta x v ↔ i ∈ A) := by
    obtain ⟨x,m,e⟩ := o.gate s h
    exact ⟨x,m,by rw [← e];simp [mt],by rw [← e];simp [mi]⟩
  by_cases a' : t ∈ v ↔ t ∈ u
  · obtain ⟨x,m,s,d⟩ := g sub (card_pair ne)
    obtain ⟨y,n,p,q⟩ := g (insert_subset mt (singleton_subset_iff.mpr l.1)) (card_pair (Ne.symm l.2.2))
    refine ⟨x,m,y,n,?_⟩
    simp only [mem_delta,mem_insert,mem_singleton] at *
    grind
  obtain ⟨x,m,s,d⟩ := g (insert_subset mi (singleton_subset_iff.mpr l.1)) (card_pair (Ne.symm l.2.1))
  obtain ⟨y,n,p,q⟩ := g (insert_subset l.1 (singleton_subset_iff.mpr r.1)) (card_pair k)
  refine ⟨x,m,y,n,?_⟩
  simp only [mem_delta,mem_insert,mem_singleton] at *
  grind

theorem Oct.same_block (o : Oct D v c) (h : Coherent D v)
    (p : Oct D u b) (mi : i ∈ c) (j : i ∈ b) : c = b := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [o.2.1,p.2.1])
  intro t mt
  by_contra n
  obtain ⟨x,m,y,k,a,z,r⟩ := p.full j mt (by rintro rfl;contradiction) v
  exact r ((o.exterior h mi (p.1 mt) n).2 x m y k a z)

end GeodesicSharing
