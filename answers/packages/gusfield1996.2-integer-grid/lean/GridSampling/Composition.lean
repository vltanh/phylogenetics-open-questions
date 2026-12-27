module
public import GridSampling.Fan
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Pairs of inputs with identical amino acid multiplicities. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

theorem spread_sum (n : ℕ) : (spread n).sum = (n+1)*(n+10) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spread,List.range_succ,List.map_append,List.sum_append,←spread,ih]
    simp
    ring

theorem pam_count (js : List ℕ) (b : Bool) (a : Letter) :
    (pamRow js b).count a = (js.length+1)*(delimiter (pamWidth js)).count a +
      js.sum*((if a=A then 5 else 0) + (if a=B then 1 else 0)) := by
  have aux : ∀ (ks : List ℕ) (g : List Letter),
      (aft true g ks b).count a = ks.length*g.count a +
        ks.sum*((if a=A then 5 else 0) + (if a=B then 1 else 0)) := by
    intro ks g
    induction ks with
    | nil => simp [aft]
    | cons j ks ih =>
      rw [aft_cons,List.count_append,List.count_append,ih]
      cases b <;> cases a <;> simp [letters,pamWord,List.count_replicate] <;> ring
  change (delimiter (pamWidth js) ++ aft true (delimiter (pamWidth js)) js b).count a = _
  rw [List.count_append,aux]
  ring

theorem matched_composition (n : ℕ) :
    (∀ b c, (pamRow (spread n) b).Perm (pamRow (concentrated n) c)) ∧
    (spread n).toFinset.card = n+1 ∧ (concentrated n).toFinset.card = 1 ∧
    (∀ j ∈ spread n, 10 ≤ j) ∧ (∀ j ∈ concentrated n, 10 ≤ j) := by
  have hc : (concentrated n).toFinset = {n+10} := by
    ext; simp [concentrated]
  have nd : (spread n).Nodup :=
    List.nodup_range.map (show Function.Injective (fun i : ℕ => 2*i+10) by
      intro a b h; dsimp at h; omega)
  refine ⟨?_,?_,by simp [hc],?_,?_⟩
  · intro b c
    apply List.perm_iff_count.mpr
    intro a
    rw [pam_count,pam_count,pamWidth,pamWidth,spread_sum]
    simp [spread,concentrated]
  · rw [List.toFinset_card_of_nodup nd]
    simp [spread]
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    omega
  intro j hj
  simp [concentrated] at hj
  omega

theorem exact_mixture (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ n : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q*((n:ℝ)/(n+2))=p := by
  have he := sub_pos.mpr hp'
  obtain ⟨n,hn⟩ := exists_nat_gt (2*p/(1-p))
  have pn : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn' := (div_lt_iff₀ he).mp hn
  refine ⟨n,p*(n+2)/n,by positivity,(div_le_iff₀ pn).mpr (by linarith),?_⟩
  field_simp

theorem attainable_probability (p ε : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 < ε) :
    ∃ n : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ |q*((n:ℝ)/(n+2))-p| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  have pos : 0 < (n:ℝ)+2 := by positivity
  refine ⟨n,p,hp,hp',?_⟩
  rw [←mul_div_assoc,abs_lt]
  have h := (div_lt_iff₀ he).mp hn
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pos]; nlinarith
  rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]; nlinarith
end GridSampling
