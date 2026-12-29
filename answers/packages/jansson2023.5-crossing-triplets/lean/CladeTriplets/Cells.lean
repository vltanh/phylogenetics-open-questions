module
public import CladeTriplets.Vote

@[expose] public noncomputable section

namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {I P Q A B U V : Clade n} {x y z : Fin n}

private theorem major_unique (u : U ∈ internal T P) (v : V ∈ internal T P)
    (h : major U x y z) (k : major V x y z) : U = V := by
  have eq := fun {a : Fin n} (a₁ : a ∈ U) (a₂ : a ∈ V) =>
    child_unique (mem_filter.mp u).1 (mem_filter.mp v).1 a₁ a₂
  unfold major at h k
  grind

private def omitMajor (T : Tree n) (P : Clade n) : Rule n :=
  fun x y z => ¬∃ U ∈ internal T P, major U x y z

private theorem exclude (T : Tree n) (P : Clade n) (w : Fin n → ℚ) (G : Rule n) :
    volume (score w (fun x y z => G x y z ∧ omitMajor T P x y z)) =
      volume (score w G) - ∑ U ∈ internal T P,
        volume (score w (fun x y z => G x y z ∧ major U x y z)) := by
  let J := fun x y z => G x y z ∧ ∃ U ∈ internal T P, major U x y z
  have diff : score w (fun x y z => G x y z ∧ omitMajor T P x y z) =
      fun x y z => score w G x y z - score w J x y z := by
    funext x y z
    by_cases u : ∃ U ∈ internal T P, major U x y z <;> simp [score,J,omitMajor,u]
  rw [diff,volume_sub]
  congr 1
  refine volume_score_sum (internal T P) J (fun U x y z => G x y z ∧ major U x y z) w ?_ ?_
  · intro a b c _
    unfold J
    aesop
  exact fun _ _ _ _ _ i u _ j v => major_unique i j u.2 v.2

private theorem repeat_at (w : Fin n → ℚ) (I A : Clade n) :
    volume (score w (fun x y z => inside I I I x y z ∧ major A x y z)) =
      6 * repeatMass w I (A ∩ I) := by
  have r := repeat_formula w I (A ∩ I) inter_subset_right
  rw [ordered_equiv] at r
  rw [← r]
  congr 2
  funext x y z
  simp only [inside,major,mem_inter]
  apply propext; tauto

private theorem joint_at (w : Fin n → ℚ) (I A B : Clade n) :
    volume (score w (fun x y z => (inside I I I x y z ∧ major A x y z) ∧ major B x y z)) =
      6 * jointMass w I (A ∩ I) (B ∩ I) := by
  have r := joint_formula w I (A ∩ I) (B ∩ I) inter_subset_right inter_subset_right
  rw [ordered_equiv] at r
  rw [← r]
  congr 2
  funext x y z
  simp only [inside,major,mem_inter]
  apply propext; tauto

theorem fan_volume (T S : Tree n) (w : Fin n → ℚ) (P Q : Clade n) :
    volume (score w (fun x y z => fanAt T P x y z ∧ fanAt S Q x y z)) =
      6 * fanCell T S w P Q := by
  let J := inside (P ∩ Q) (P ∩ Q) (P ∩ Q)
  have split : (fun x y z => fanAt T P x y z ∧ fanAt S Q x y z) =
      fun x y z => (J x y z ∧ omitMajor S Q x y z) ∧ omitMajor T P x y z := by
    funext x y z
    simp only [J,fanAt,omitMajor,inside,mem_inter]
    apply propext; tauto
  rw [split,exclude,exclude]
  have reorder (U : Clade n) :
      (fun x y z => (J x y z ∧ omitMajor S Q x y z) ∧ major U x y z) =
      fun x y z => (J x y z ∧ major U x y z) ∧ omitMajor S Q x y z := by
    funext x y z
    apply propext; tauto
  simp only [reorder,exclude,J,ordered_third,repeat_at,joint_at,fanCell,sum_sub_distrib,← mul_sum]
  ring

private theorem root_pair (d : x ≠ y) (a : x ∈ P) (b : y ∈ P) : 1 < P.card :=
  one_lt_card.mpr ⟨x,a,y,b,d⟩

private theorem grow (p : P ∈ inner T) (u : U ∈ T.nodes) (s : U ⊂ P)
    (a : x ∈ U) (b : y ∈ U) (d : x ≠ y) :
    ∃ H ∈ internal T P, U ⊆ H := by
  obtain ⟨node,big⟩ := mem_filter.mp p
  obtain ⟨H,h,m⟩ := child_of node ((ssubset_def.mp s).1 a) big
  have sub : U ⊆ H := by
    rcases T.chain u (child_info h).1 a m with sub|sub
    · exact sub
    by_contra no
    have t := parent_le (T.inhabited_nodes _ (child_info h).1) u (ssubset_def.mpr ⟨sub,no⟩)
    rw [(child_info h).2.2] at t
    exact (ssubset_def.mp s).2 t
  exact ⟨H,mem_filter.mpr ⟨h,root_pair d (sub a) (sub b)⟩,sub⟩

private theorem if_shows (p : P ∈ inner T) (s : shows T x y z)
    (m : x ∈ P) (t : z ∈ P) (d : x ≠ y) :
    ∃ H ∈ internal T P, x ∈ H ∧ y ∈ H := by
  obtain ⟨U,u,a,b,c⟩ := s
  have h := (T.chain u (mem_filter.mp p).1 a m).resolve_right (fun q => c (q t))
  obtain ⟨H,i,sub⟩ := grow p u (ssubset_def.mpr ⟨h,fun q => c (q t)⟩) a b d
  exact ⟨H,i,sub a,sub b⟩

theorem fan_location (T : Tree n) (P : Clade n) (p : P ∈ inner T)
    (x y z : Fin n) (d : Distinct x y z) :
    fanAt T P x y z ↔ shape T x y z = 0 ∧ cover T {x,y,z} = P := by
  have nonempty : ({x,y,z} : Clade n).Nonempty := by simp
  have ci := cover_node T nonempty
  have sub := sub_cover T nonempty
  have a := sub (show x ∈ ({x,y,z} : Clade n) by simp)
  have b := sub (show y ∈ ({x,y,z} : Clade n) by simp)
  have c := sub (show z ∈ ({x,y,z} : Clade n) by simp)
  have zero : shape T x y z = 0 ↔
      ¬shows T x y z ∧ ¬shows T x z y ∧ ¬shows T y z x := by
    unfold shape
    split_ifs <;> simp_all
  rw [zero]
  constructor
  · rintro ⟨i,j,k,no⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro s
      obtain ⟨H,h,u,v⟩ := if_shows p s i k d.1
      exact no ⟨H,h,Or.inl ⟨u,v⟩⟩
    · intro s
      obtain ⟨H,h,u,v⟩ := if_shows p s i j d.2.1
      exact no ⟨H,h,Or.inr (Or.inl ⟨u,v⟩)⟩
    · intro s
      obtain ⟨H,h,u,v⟩ := if_shows p s j i d.2.2
      exact no ⟨H,h,Or.inr (Or.inr ⟨u,v⟩)⟩
    · have e := (cover_le nonempty (mem_filter.mp p).1).mpr (by simp [insert_subset_iff,singleton_subset_iff,i,j,k])
      by_contra ne
      obtain ⟨H,h,g⟩ := grow p ci (Finset.ssubset_iff_subset_ne.mpr ⟨e,ne⟩) a b d.1
      exact no ⟨H,h,Or.inl ⟨g a,g b⟩⟩
  rintro ⟨⟨l,r,m⟩,rfl⟩
  refine ⟨a,b,c,?_⟩
  rintro ⟨H,h,q⟩
  obtain ⟨u,s,_⟩ := child_info (mem_filter.mp h).1
  apply (ssubset_def.mp s).2
  apply (cover_le nonempty u).mpr
  rcases q with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · have k : z ∈ H := Classical.byContradiction fun k => l ⟨H,u,i,j,k⟩
    simp [insert_subset_iff,singleton_subset_iff,i,j,k]
  · have k : y ∈ H := Classical.byContradiction fun k => r ⟨H,u,i,j,k⟩
    simp [insert_subset_iff,singleton_subset_iff,i,j,k]
  · have k : x ∈ H := Classical.byContradiction fun k => m ⟨H,u,i,j,k⟩
    simp [insert_subset_iff,singleton_subset_iff,i,j,k]

private theorem no_shape (T : Tree n) (x y z : Fin n) :
    shape T x y z = 0 ↔ ¬shows T x y z ∧ ¬shows T x z y ∧ ¬shows T y z x := by
  unfold shape
  split_ifs <;> simp_all

private theorem no_perm (T : Tree n) (x y z : Fin n) :
    (shape T y x z = 0 ↔ shape T x y z = 0) ∧
    (shape T x z y = 0 ↔ shape T x y z = 0) := by
  simp only [no_shape,shows_swap (a:=y) (b:=x) (c:=z),shows_swap (a:=z) (b:=y) (c:=x)]
  tauto

private theorem all_fan_score (T S : Tree n) (w : Fin n → ℚ) :
    volume (score w (fun x y z => shape T x y z = 0 ∧ shape S x y z = 0)) =
      6 * tripleWeight T S w (fun i j => i = 0 ∧ j = 0) := by
  apply score_volume
  intro a b c
  simp only [hits,(no_perm T a b c).1,(no_perm T a b c).2,(no_perm S a b c).1,(no_perm S a b c).2,
    (no_perm T b a c).2,(no_perm S b a c).2,(no_perm T a c b).1,(no_perm S a c b).1,
    (no_perm T c a b).2,(no_perm S c a b).2]
  ring

private theorem cover_inner (T : Tree n) (d : Distinct x y z) :
    cover T {x,y,z} ∈ inner T := by
  have nonempty : ({x,y,z} : Clade n).Nonempty := by simp
  have sub := sub_cover T nonempty
  exact mem_filter.mpr ⟨cover_node _ nonempty,root_pair d.1 (sub (by simp)) (sub (by simp))⟩

theorem fan_dense (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i = 0 ∧ j = 0) =
      ∑ P ∈ inner T, ∑ Q ∈ inner S, fanCell T S w P Q := by
  apply mul_left_cancel₀ (show (6:ℚ) ≠ 0 by norm_num)
  rw [← all_fan_score]
  let G := fun (p : Clade n × Clade n) x y z =>
    fanAt T p.1 x y z ∧ fanAt S p.2 x y z
  rw [volume_score_sum (inner T ×ˢ inner S) _ G w]
  · rw [sum_product]
    simp only [G,fan_volume,mul_sum]
  · intro x y z d
    constructor
    · rintro ⟨u,v⟩
      have a := cover_inner T d
      have b := cover_inner S d
      exact ⟨(_, _),mem_product.mpr ⟨a,b⟩,
        (fan_location T _ a _ _ _ d).mpr ⟨u,rfl⟩,(fan_location S _ b _ _ _ d).mpr ⟨v,rfl⟩⟩
    · rintro ⟨⟨P,Q⟩,i,p,q⟩
      exact ⟨((fan_location T _ (mem_product.mp i).1 _ _ _ d).mp p).1,
        ((fan_location S _ (mem_product.mp i).2 _ _ _ d).mp q).1⟩
  rintro x y z d ⟨U,V⟩ i ⟨a,b⟩ ⟨P,Q⟩ j ⟨p,q⟩
  obtain ⟨u,v⟩ := mem_product.mp i
  obtain ⟨r,s⟩ := mem_product.mp j
  exact Prod.ext (((fan_location T _ u _ _ _ d).mp a).2.symm.trans
    ((fan_location T _ r _ _ _ d).mp p).2)
    (((fan_location S _ v _ _ _ d).mp b).2.symm.trans
    ((fan_location S _ s _ _ _ d).mp q).2)

end CladeTriplets
