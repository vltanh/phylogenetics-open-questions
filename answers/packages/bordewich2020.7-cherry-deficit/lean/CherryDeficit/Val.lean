module
public import CherryDeficit.Layout
@[expose] public noncomputable section
namespace CherryDeficit
open List
variable {ι : Type} [Fintype ι] (c : ι → Bool) (r : ι → ℤ)

theorem orders {a b : List ι} (h : a.Perm (blue c)) (g : b.Perm (red c)) :
    (a ++ b).Nodup ∧ ∀ i, i ∈ a ++ b := by
  have x : a.Nodup := h.nodup_iff.mpr ((indices_nd ι).filter _)
  have y : b.Nodup := g.nodup_iff.mpr ((indices_nd ι).filter _)
  rw [nodup_append]
  refine ⟨⟨x,y,?_⟩,?_⟩
  · intro i hi j hj e
    subst j
    have := (mem_filter.mp (g.mem_iff.mp hj)).2
    have z := (mem_filter.mp (h.mem_iff.mp hi)).2
    simp [this] at z
  intro i
  rw [mem_append,h.mem_iff,g.mem_iff]
  simp [blue,red]

theorem slots_order :
    (topSlots c r).Nodup ∧ ∀ v, v ∈ topSlots c r ↔ (∃ i : ι, left i = v) ∨ ∃ i : ι, right i = v := by
  obtain ⟨a,b⟩ := orders c (Perm.refl _) (byScore_perm _ r)
  obtain ⟨d,e⟩ := orders c ((reverse_perm _).trans (byScore_perm _ r)) (Perm.refl _)
  unfold topSlots
  refine ⟨nodup_append.mpr ⟨a.map l_inj,d.map r_inj,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    exact lr i j
  intro v
  simp only [mem_append,mem_map]
  constructor
  · exact Or.imp (fun ⟨i,_,h⟩ => ⟨i,h⟩) (fun ⟨i,_,h⟩ => ⟨i,h⟩)
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact .inl ⟨_,mem_append.mp (b i),rfl⟩
  exact .inr ⟨_,mem_append.mp (e i),rfl⟩

@[simp] theorem xs : (build c r).slots 0 = 1 :: 1 :: topSlots c r := by simp [build]
@[simp] theorem ys : (build c r).slots 1 = (indices ι).map (early c) := by simp [build]

theorem points {v w} (h : v ∈ taxa ι) (e : w ∈ (build c r).slots v) :
    w ∈ taxa ι ∧ (build c r).order.idxOf v < (build c r).order.idxOf w := by
  rcases tax_cases c h with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · simp only [xs,mem_cons,(slots_order c r).2] at e
    rcases e with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> exact ⟨by simp,zero_up c r (by simp)⟩
  · rw [ys] at e
    obtain ⟨i,_,rfl⟩ := mem_map.mp e
    exact ⟨emem .., one_up c r (e0 c i) (e1 c i)⟩
  · rw [eslots,mem_singleton] at e
    subst w
    exact ⟨tmem ..,rises c r ..⟩
  simp at e

theorem single_hit (i) :
    ((build c r).slots 0).count (early c i) = 1 ∧ ((build c r).slots 0).count (late c i) = 1 := by
  obtain ⟨nd,mem⟩ := slots_order c r
  have both : left i ∈ topSlots c r ∧ right i ∈ topSlots c r := by simp [mem]
  have a := count_eq_one_of_mem nd both.1
  have b := count_eq_one_of_mem nd both.2
  by_cases h : c i <;> simp [early,late,h,a,b,Ne.symm (l1 i),Ne.symm (r1 i)]

theorem receiving {v} (m : v ∈ taxa ι) :
    (∑ u ∈ taxa ι, ((build c r).slots u).count v) =
      if (build c r).order.head? = some v then 0 else 2 := by
  have := (slots_order c r).2
  have no1 : 1 ∉ topSlots c r := by simp [this]
  have sum {v a : ℕ} (ha : a ∈ taxa ι) (p : a ≠ 0)
      (rest : ∀ u ∈ taxa ι, u ≠ 0 → u ≠ a → v ∉ (build c r).slots u) :
      (∑ u ∈ taxa ι, ((build c r).slots u).count v) =
      ((build c r).slots 0).count v + ((build c r).slots a).count v := by
    rw [← Finset.sum_subset (Finset.insert_subset (zero_mem ι) (Finset.singleton_subset_iff.mpr ha))
      (fun u hu hm => count_eq_zero_of_not_mem (rest u hu
        (fun e => hm (by simp [e])) (fun e => hm (by simp [e])))),
      Finset.sum_insert (by simp [Ne.symm p]),Finset.sum_singleton]
  rcases tax_cases c m with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · rw [Finset.sum_eq_zero]
    · simp [build]
    intro u hu
    apply count_eq_zero_of_not_mem
    exact fun he => (points c r hu he).2.not_ge (by simp [build])
  · rw [sum (one_mem _) (by decide)]
    · rw [xs,ys]
      simp [build,no1,count_eq_zero_of_not_mem]
    intro u h z w
    rcases tax_cases c h with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;> simp_all [Ne.symm (t1 c _)]
  · rw [sum (one_mem _) (by decide)]
    · have a : ((build c r).slots 1).count (early c i) = 1 := by
        rw [ys]; exact count_eq_one_of_mem ((indices_nd ι).map (e_inj c)) (by simp)
      rw [a,(single_hit c r i).1]; simp [build,Ne.symm (e0 c i)]
    intro u h z w
    rcases tax_cases c h with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩ <;> simp_all
  · rw [sum (emem c i) (e0 c i)]
    · rw [(single_hit c r i).2,eslots];simp [build,Ne.symm (t0 c i)]
    intro u h z w
    rcases tax_cases c h with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · contradiction
    · simp
    · rw [eslots,mem_singleton]
      exact fun e => w (congrArg _ ((t_inj c e).symm))
    simp

theorem build_valid : Valid (taxa ι) (build c r) :=
  ⟨order_nd c r,by ext v; rw [mem_toFinset,order_mem],
   fun _ h _ e => points c r h e,fun _ m => receiving c r m⟩

end CherryDeficit
