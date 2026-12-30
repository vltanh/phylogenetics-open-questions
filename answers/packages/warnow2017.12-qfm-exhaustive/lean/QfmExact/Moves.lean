module

public import QfmExact.Records

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}


def signed (q : Quartet) (A : Side) : ℤ :=
  if A ∩ q.support ∈ q.pairs then 1 else if (A ∩ q.support).card = 2 then -1 else 0

theorem signed_sum (i : Input) (A : Side) :
    i.score A = (i.quartets.map (fun p => (p.2 : ℤ) * signed p.1 A)).sum := by
  unfold Input.score Input.satisfied Input.violated
  induction i.quartets with
  | nil => simp
  | cons p rest ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [signed,List.filter_cons]
    by_cases h : A ∩ p.1.support ∈ p.1.pairs <;>
      by_cases u : (A ∩ p.1.support).card = 2 <;> simp [h,u] <;> omega

theorem signed_restrict (i : Input) (B : Side) (d : ℕ) (A : Side) :
    (i.restrict B d).score A = (i.quartets.map (fun p => (p.2 : ℤ) *
      if (p.1.support \ B).card ≤ 1 then signed (renamed B d p.1) A else 0)).sum := by
  rw [signed_sum]
  unfold Input.restrict
  simp only
  induction i.quartets with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : (p.1.support \ B).card ≤ 1
    · simp only [List.filterMap_cons,h,ite_true,List.map_cons,List.sum_cons,ih]
      rfl
    simp [h,ih]

variable {q : Quartet} {x : ℕ}

private theorem signed_reverse (q : Quartet) (A : Side) (h : Sound X q) :
    signed q (X \ A) = signed q A := by
  have rev (C : Side) (hc : C ∈ q.pairs) := (h.2.2.2 C hc).2.2
  have e : (X \ A) ∩ q.support = q.support \ (A ∩ q.support) := by
    ext i
    have k : i ∈ q.support → i ∈ X := fun e => h.1 e
    simp
    grind
  have p : q.support \ (A ∩ q.support) ∈ q.pairs ↔ A ∩ q.support ∈ q.pairs := by
    refine ⟨fun e => ?_,rev _⟩
    simpa only [Finset.sdiff_sdiff_eq_self inter_subset_right] using rev _ e
  have c : (q.support \ (A ∩ q.support)).card = 2 ↔ (A ∩ q.support).card = 2 := by
    rw [card_sdiff_of_subset inter_subset_right,h.2.1]; omega
  simp only [signed,e,p,c]

theorem Regular.reverse (h : Regular i) (A : Side) : i.score (i.taxa \ A) = i.score A := by
  rw [signed_sum,signed_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [signed_reverse _ _ (h _ hp)]

private theorem signed_rename (h : Sound X q) (hd : d ∉ B)
    (one : (q.support \ B).card ≤ 1) (x : ℕ) :
    signed (renamed B d q) {d,x} = signed q (insert x (X \ B)) := by
  let U := insert x (X \ B) ∩ q.support
  have same (a : ℕ) (ha : a ∈ q.support) : rename B d a ∈ ({d,x} : Side) ↔
      a ∈ insert x (X \ B) := by
    have t := h.1 ha
    by_cases l : a ∈ B
    · have n : a ≠ d := fun e => hd (e ▸ l)
      simp [rename,l,n]
    simp [rename,l,t]
  have e : ({d,x} : Side) ∩ (renamed B d q).support = U.image (rename B d) := by
    ext i
    constructor
    · intro g
      obtain ⟨s,p⟩ := mem_inter.mp g
      obtain ⟨a,ha,rfl⟩ := mem_image.mp p
      exact mem_image_of_mem _ (mem_inter.mpr ⟨(same a ha).mp s,ha⟩)
    intro g
    obtain ⟨a,ha,rfl⟩ := mem_image.mp g
    obtain ⟨s,p⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨(same a p).mpr s,mem_image_of_mem _ p⟩
  have u : U ⊆ q.support := inter_subset_right
  have inj := rename_inj hd one
  have p : U.image (rename B d) ∈ (renamed B d q).pairs ↔ U ∈ q.pairs := by
    refine ⟨?_,fun hu => mem_image_of_mem (fun C : Side => C.image (rename B d)) hu⟩
    intro hu
    obtain ⟨C,hc,he⟩ := mem_image.mp hu
    have sc := (h.2.2.2 C hc).1
    have ec : C = U := by
      ext a
      constructor
      · intro ha
        have p : rename B d a ∈ U.image (rename B d) := he ▸ mem_image_of_mem _ ha
        obtain ⟨z,hz,ez⟩ := mem_image.mp p
        exact inj (u hz) (sc ha) ez ▸ hz
      intro ha
      have p : rename B d a ∈ C.image (rename B d) := he.symm ▸ mem_image_of_mem _ ha
      obtain ⟨z,hz,ez⟩ := mem_image.mp p
      exact inj (sc hz) (u ha) ez ▸ hz
    exact ec ▸ hc
  rw [signed,signed,e,card_image_of_injOn (inj.mono (by exact u))]
  simp only [p,U]

def loss (B : Side) (x : ℕ) (W : Side) : ℕ :=
  if x ∈ W ∧ (W \ B).card = 2 then 1 else 0

theorem move_record (h : Sound X q) (hd : d ∉ B) (hx : x ∈ B) :
    signed q (X \ B) +
      (if (q.support \ B).card ≤ 1 then signed (renamed B d q) {d,x} else 0) ≤
      signed q (insert x (X \ B)) + loss B x q.support := by
  have eq : (X \ B) ∩ q.support = q.support \ B := by
    ext i
    have k : i ∈ q.support → i ∈ X := fun e => h.1 e
    simp
    grind
  have zero (A : Side) (c : (A ∩ q.support).card ≠ 2) : signed q A = 0 := by
    have hp : A ∩ q.support ∉ q.pairs := fun h' => c (h.2.2.2 _ h').2.1
    simp [signed,hp,c]
  by_cases one : (q.support \ B).card ≤ 1
  · rw [ite_eq_left one,signed_rename h hd one,zero (X \ B) (by rw [eq]; omega),zero_add]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  rw [ite_eq_right one,add_zero]
  by_cases hit : x ∈ q.support
  · have e : insert x (X \ B) ∩ q.support = insert x (q.support \ B) := by
      rw [← eq]
      ext i
      simp
      grind
    have c : (insert x (X \ B) ∩ q.support).card ≠ 2 := by
      rw [e,card_insert_of_notMem (show x ∉ q.support \ B from fun r => (mem_sdiff.mp r).2 hx)]
      omega
    rw [zero _ c,zero_add]
    by_cases two : (q.support \ B).card = 2
    · simp only [loss,hit,two,and_self,ite_true,Nat.cast_one,signed]
      split_ifs <;> decide
    rw [zero _ (by rw [eq]; exact two)]
    exact Int.natCast_nonneg _
  have e : insert x (X \ B) ∩ q.support = (X \ B) ∩ q.support := by ext a; simp; grind
  simp [signed,e,loss,hit]

end QfmExact
