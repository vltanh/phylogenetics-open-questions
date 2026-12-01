module
public import QuartetMaximum.Defs

@[expose] public section
namespace QuartetMaximum

def value (n : ℕ) : ℤ :=
  if _h : n<2 then 0 else
    value (n/2) + value ((n+1)/2) + toll (n/2 : ℕ) ((n+1)/2 : ℕ)
termination_by n
decreasing_by all_goals omega

theorem value_split (n : ℕ) :
    value n = value (n/2) + value ((n+1)/2) + toll (n/2 : ℕ) ((n+1)/2 : ℕ) := by
  by_cases h : n<2
  · have z : value 0=0 := by rw [value]; simp
    have o : value 1=0 := by rw [value]; simp
    interval_cases n <;> norm_num [z,o,toll]
  · rw [value]
    simp only [h, ↓reduceDIte]

theorem split_of_close {a b n : ℕ} (total : a+b=n) (ab : a≤b) (ba : b≤a+1) :
    a=n/2 ∧ b=(n+1)/2 := by omega

theorem value_close {a b : ℕ} (ab : a≤b+1) (ba : b≤a+1) :
    value (a+b)=value a+value b+toll a b := by
  rcases le_total a b with h|h
  · have ⟨u,v⟩ := split_of_close rfl h ba
    conv_lhs => rw [value_split,u.symm,v.symm]
  · have ⟨u,v⟩ := split_of_close (a:=b) (b:=a) (n:=a+b) (by omega) h ab
    conv_lhs => rw [value_split,u.symm,v.symm]
    unfold toll
    ring

theorem toll_swap (a b : ℤ) : toll a b=toll b a := by unfold toll; ring

theorem recross (a b : ℕ) (pa : 0<a) (far : a+1<b) :
    let A := a/2
    let B := (a+1)/2
    let C := b/2
    let D := (b+1)/2
    toll (A+B : ℕ) (C+D : ℕ)+toll A B+toll C D <
      toll (A+D : ℕ) (B+C : ℕ)+toll A D+toll B C := by
  dsimp only
  set x := a/2 with ex
  set y := b/2 with ey
  have ha : a=2*x ∨ a=2*x+1 := by omega
  have hb : b=2*y ∨ b=2*y+1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have xp : (0:ℤ)<x := by omega
    have xy : (x:ℤ)<y := by omega
    simp only [show (a+1)/2=x by omega,show (b+1)/2=y by omega,Nat.cast_add]
    have h : 0 < 4*(x:ℤ)*y*((y:ℤ)-x)^2 := by
      have yp : (0:ℤ)<y := by omega
      have gap : 0<(y:ℤ)-x := by omega
      positivity
    unfold toll
    linarith only [h,show
      (x+x:ℤ)*(x+x-1)*(y+y)*(y+y-1)+x*(x-1)*x*(x-1)+y*(y-1)*y*(y-1)
      +4*x*y*(y-x)^2=(x+y)*(x+y-1)*(x+y)*(x+y-1)+x*(x-1)*y*(y-1)+x*(x-1)*y*(y-1) by ring]
  · have xp : (0:ℤ)<x := by omega
    have xy : (x:ℤ)<y := by omega
    simp only [show (a+1)/2=x by omega,show (b+1)/2=y+1 by omega,Nat.cast_add,Nat.cast_one]
    let p : ℤ := x
    let q : ℤ := y
    have pp : 0<p := xp
    have pq : p<q := xy
    have h : 0 < 2*p*(q-p)*(2*q+1)*(q-p+1) := by
      have : 0 < q-p := by omega
      have : 0 ≤ q := by omega
      positivity
    calc
      _ < _ + (2*p*(q-p)*(2*q+1)*(q-p+1)) := lt_add_of_pos_right _ h
      _ = _ := by simp only [p,q,toll]; ring
  · have yp : (0:ℤ)<y := by omega
    have xy : (x:ℤ)+1<y := by omega
    simp only [show (a+1)/2=x+1 by omega,show (b+1)/2=y by omega,Nat.cast_add,Nat.cast_one]
    let p : ℤ := x
    let q : ℤ := y
    have qpos : 0<q := yp
    have ppos : 0≤p := by positivity
    have pq : p+1<q := xy
    have h : 0 < 2*q*(q-p)*(2*p+1)*(q-p-1) := by
      have gap : 0<q-p := by omega
      have gapOne : 0<q-p-1 := by omega
      positivity
    calc
      _ < _ + (2*q*(q-p)*(2*p+1)*(q-p-1)) := lt_add_of_pos_right _ h
      _ = _ := by simp only [p,q,toll]; ring
  · have xy : (x:ℤ)<y := by omega
    simp only [show (a+1)/2=x+1 by omega,show (b+1)/2=y+1 by omega,Nat.cast_add,Nat.cast_one]
    let p : ℤ := x
    let q : ℤ := y
    have ppos : 0≤p := by positivity
    have qpos : 0≤q := by positivity
    have pq : p<q := xy
    have h : 0 < 2*(q-p)^2*(2*p*q+p+q+1) := by
      have : 0 < q-p := by omega
      positivity
    calc
      _ < _ + (2*(q-p)^2*(2*p*q+p+q+1)) := lt_add_of_pos_right _ h
      _ = _ := by simp only [p,q,toll]; ring

theorem value_ordered (n : ℕ) (a b : ℕ) (total : a+b=n) (ab : a≤b) :
    value a+value b+toll a b≤value n ∧
    (value a+value b+toll a b=value n ↔ a=0 ∨ b≤a+1) := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases near : b≤a+1
    · have exactness := value_close (a:=a) (b:=b) (by omega) near
      rw [total] at exactness
      exact ⟨exactness.ge,⟨fun _=>Or.inr near,fun _=>exactness.symm⟩⟩
    · by_cases az : a=0
      · subst a
        have z : value 0=0 := by rw [value]; simp
        simp only [z,Nat.cast_zero,toll,zero_mul,zero_add,zero_sub]
        have eq : b=n := by omega
        subst n
        simp
      · have pos : 0<a := by omega
        let A := a/2
        let B := (a+1)/2
        let C := b/2
        let D := (b+1)/2
        have sa : A+B=a := by dsimp [A,B];omega
        have sb : C+D=b := by dsimp [C,D];omega
        have ac : A≤D := by dsimp [A,D];omega
        have bc : B≤C := by dsimp [B,C];omega
        have smaller₁ : A+D<n := by dsimp [A,D];omega
        have smaller₂ : B+C<n := by dsimp [B,C];omega
        have one := (ih (A+D) smaller₁ A D rfl ac).1
        have two := (ih (B+C) smaller₂ B C rfl bc).1
        have mix := recross a b pos (by omega)
        change toll (A+B : ℕ) (C+D : ℕ)+toll A B+toll C D <
          toll (A+D : ℕ) (B+C : ℕ)+toll A D+toll B C at mix
        have near₁ : A+D≤B+C+1 := by dsimp [A,B,C,D];omega
        have near₂ : B+C≤A+D+1 := by dsimp [A,B,C,D];omega
        have out := value_close near₁ near₂
        rw [show A+D+(B+C)=n by omega] at out
        have oldA : value a=value A+value B+toll A B := value_split a
        have oldB : value b=value C+value D+toll C D := value_split b
        rw [oldA,oldB]
        rw [sa,sb] at mix
        have strict : value A+value B+toll A B+(value C+value D+toll C D)+toll a b<value n := by omega
        exact ⟨strict.le,⟨fun eq=>False.elim (ne_of_lt strict eq),fun h=>False.elim (h.elim az near)⟩⟩

end QuartetMaximum
