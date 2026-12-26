module

public import QfmExact.Moves

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}


variable {x : ℕ}

private theorem pair_bound (A : Side) (m : ℕ → ℕ) :
    ∑ C ∈ A.powersetCard 2, C.prod m ≤ (A.sum m).choose 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    have e : (insert x A).powersetCard 2 =
        A.powersetCard 2 ∪ (A.image (fun y => ({x,y} : Side))) := by
      rw [powersetCard_succ_insert hx 1,powersetCard_one]
      ext U
      simp
    have dis : Disjoint (A.powersetCard 2) (A.image (fun y => ({x,y} : Side))) := by
      refine disjoint_left.mpr ?_
      intro S hs hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact hx ((mem_powersetCard.mp hs).1 (by simp))
    have inj : Set.InjOn (fun y => ({x,y} : Side)) A := by
      intro y hy z hz eq
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      change ({x,y} : Side) = {x,z} at eq
      have k : y ∈ ({x,z} : Side) := eq ▸ mem_insert_of_mem (mem_singleton_self y)
      simpa [ne] using k
    rw [e,sum_union dis,sum_image inj,sum_insert hx]
    have p : (∑ y ∈ A, ({x,y} : Side).prod m) = m x * A.sum m := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro y hy
      have ne : x ≠ y := fun e => hx (e.symm ▸ hy)
      simp [prod_insert,ne]
    rw [p]
    refine (Nat.add_le_add_right ih _).trans ?_
    generalize m x = a
    generalize A.sum m = b
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_add,Nat.choose_succ_succ,Nat.choose_one_right,Nat.succ_mul]
      norm_num at *
      omega

private theorem loss_sum (sub : B ⊆ X) (hx : x ∈ B) (m : ℕ → ℕ) :
    (∑ W ∈ X.powersetCard 4, W.prod m * loss B x W) =
      m x * (B.erase x).sum m * ∑ C ∈ (X \ B).powersetCard 2, C.prod m := by
  let F := (X.powersetCard 4).filter (fun W => x ∈ W ∧ (W \ B).card = 2)
  let G := ((B.erase x).powersetCard 1) ×ˢ ((X \ B).powersetCard 2)
  have eq : (∑ W ∈ F, W.prod m) =
      ∑ R ∈ G, m x * (R.1.prod m) * (R.2.prod m) := by
    have parts (W : Side) (hw : W ∈ F) :
        ((W ∩ B).erase x, W \ B) ∈ G ∧ insert x ((W ∩ B).erase x) ∪ (W \ B) = W := by
      obtain ⟨sc,k,e⟩ := mem_filter.mp hw
      obtain ⟨s,c⟩ := mem_powersetCard.mp sc
      have xw := mem_inter.mpr (And.intro k hx)
      have h := card_sdiff_add_card_inter W B
      refine ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ inter_subset_right,?_⟩,
        mem_powersetCard.mpr ⟨sdiff_subset_sdiff s Subset.rfl,e⟩⟩,?_⟩
      · rw [card_erase_of_mem xw]; omega
      rw [insert_erase xw]
      ext i; simp
    refine sum_bij (fun W _ => ((W ∩ B).erase x, W \ B)) (fun W hw => (parts W hw).1) ?_ ?_ ?_
    · intro S hs T ht e
      rw [Prod.mk.injEq] at e
      exact (parts S hs).2.symm.trans (by rw [e.1,e.2,(parts T ht).2])
    · rintro ⟨P,Q⟩ hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      obtain ⟨ps,pc⟩ := mem_powersetCard.mp hu
      obtain ⟨qs,qc⟩ := mem_powersetCard.mp hv
      have ps' := Subset.trans ps (erase_subset _ _)
      have xP : x ∉ P := fun r => (mem_erase.mp (ps r)).1 rfl
      have sb := insert_subset hx ps'
      have d : Disjoint (insert x P) Q := disjoint_left.mpr
        (fun _ h k => (mem_sdiff.mp (qs k)).2 (sb h))
      let W := insert x P ∪ Q
      have u : W \ B = Q := by
        ext a
        have h : a ∈ Q → a ∉ B := fun g => (mem_sdiff.mp (qs g)).2
        have l : a ∈ P → a ∈ B := fun g => ps' g
        simp [W]; grind
      have v : W ∩ B = insert x P := by
        ext a
        have h : a ∈ Q → a ∉ B := fun g => (mem_sdiff.mp (qs g)).2
        have l : a ∈ P → a ∈ B := fun g => ps' g
        simp [W]; grind
      refine ⟨W,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (Subset.trans sb sub)
        (Subset.trans qs sdiff_subset),?_⟩,by simp [W],u ▸ qc⟩,?_⟩
      · unfold W
        rw [card_union_of_disjoint d,card_insert_of_notMem xP,pc,qc]
      simp [u,v,erase_insert xP]
    · intro W hw
      have d : Disjoint (insert x ((W ∩ B).erase x)) (W \ B) := by
        rw [insert_erase (mem_inter.mpr ⟨(mem_filter.mp hw).2.1,hx⟩)]
        exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 (mem_inter.mp x).2
      calc
        W.prod m = (insert x ((W ∩ B).erase x) ∪ (W \ B)).prod m :=
          congrArg (fun K : Side => K.prod m) (parts W hw).2.symm
        _ = _ := by rw [prod_union d,prod_insert (notMem_erase _ _)]
  simp only [loss,mul_ite,mul_one,mul_zero,← sum_filter]
  rw [eq]
  unfold G
  rw [sum_product,powersetCard_one,sum_map]
  simp [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem last_move (reg : Regular i) (prod : ProductSupports i m)
    (sub : B ⊆ i.taxa) (hd : d ∉ B) (hx : x ∈ B)
    (stable : i.score (insert x (i.taxa \ B)) ≤ i.score (i.taxa \ B)) :
    (i.restrict B d).score {d,x} ≤
      ((m x * (B.erase x).sum m * ((i.taxa \ B).sum m).choose 2 : ℕ) : ℤ) := by
  have le := Nat.mul_le_mul_left (m x * (B.erase x).sum m) (pair_bound (i.taxa \ B) m)
  rw [← loss_sum sub hx,← prod] at le
  have h : i.score (i.taxa \ B) + (i.restrict B d).score {d,x} ≤
      i.score (insert x (i.taxa \ B)) +
        ((i.quartets.map (fun p => p.2 * loss B x p.1.support)).sum : ℕ) := by
    rw [signed_sum,signed_restrict,signed_sum]
    push_cast
    simp only [List.map_map,Function.comp_def]
    rw [← List.sum_map_add,← List.sum_map_add]
    refine List.sum_le_sum ?_
    intro p hp
    rw [Nat.cast_mul,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (move_record (reg _ hp) hd hx) (Int.natCast_nonneg _)
  omega

end QfmExact
