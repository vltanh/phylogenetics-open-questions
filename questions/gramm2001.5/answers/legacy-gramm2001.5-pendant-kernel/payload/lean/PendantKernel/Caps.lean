module
public import PendantKernel.Defs
@[expose] public section
namespace PendantKernel

theorem capped_mul (K a b : Nat) :
    min K (min K a*min K b)=min K (a*b) := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  rcases eq_or_ne K 0 with rfl|hK
  · simp
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  by_cases A : K≤a <;> by_cases B : K≤b
  · have one : 1≤K := by omega
    have ha' : K≤a*b := by nlinarith
    simp [min_eq_left A,min_eq_left B,min_eq_left ha',min_eq_left (show K≤K*K by nlinarith)]
  · have hb' : b≤K := by omega
    have ha' : K≤a*b := by nlinarith
    simp [min_eq_left A,min_eq_right hb',min_eq_left ha',min_eq_left (show K≤K*b by nlinarith)]
  · have ha' : a≤K := by omega
    have hb' : K≤a*b := by nlinarith
    simp [min_eq_right ha',min_eq_left B,min_eq_left hb',min_eq_left (show K≤a*K by nlinarith)]
  · simp [min_eq_right (show a≤K by omega),min_eq_right (show b≤K by omega)]

theorem capped_product (K : Nat) (s : List Nat) :
    min K ((s.map (min K)).prod)=min K s.prod := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = min K (min K a * min K (s.map (min K)).prod) := by
        simpa [min_assoc] using (capped_mul K (min K a) (s.map (min K)).prod).symm
      _ = _ := by rw [ih,capped_mul]

theorem capped_sum (K : Nat) (a b : List Nat) (same : a.map (min K)=b.map (min K)) :
    min K a.sum=min K b.sum := by
  induction a generalizing b with
  | nil =>
    have hb : b = [] := by simpa using same.symm
    subst b
    rfl
  | cons x a ih =>
    cases b with
    | nil => simp at same
    | cons y b =>
      simp only [List.map_cons,List.cons.injEq] at same
      have tail := ih b same.2
      simp only [List.sum_cons]
      omega


theorem capped_add (K a b : Nat) : min K (a+b) = min K (min K a + min K b) := by omega

theorem capped_finset_sum {α : Type*} (K : Nat) (S : Finset α) (f g : α → Nat)
    (same : ∀ x ∈ S, min K (f x) = min K (g x)) :
    min K (∑ x ∈ S, f x) = min K (∑ x ∈ S, g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx,Finset.sum_insert hx,
      capped_add K (f x) (∑ y ∈ S, f y),capped_add K (g x) (∑ y ∈ S, g y),
      same x (by simp),ih (fun y hy => same y (by simp [hy]))]

theorem capped_finset_product {α : Type*} (K : Nat) (S : Finset α) (f g : α → Nat)
    (same : ∀ x ∈ S, min K (f x) = min K (g x)) :
    min K (∏ x ∈ S, f x) = min K (∏ x ∈ S, g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx,
      ← capped_mul K (f x) (∏ y ∈ S, f y),← capped_mul K (g x) (∏ y ∈ S, g y),
      same x (by simp),ih (fun y hy => same y (by simp [hy]))]

end PendantKernel
