module

public import QuintetIdeals.Transfer

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial

/-- Read (a,b,c,d,f,k) as (y,b,t,n,r,k) in the common chart. -/
def chart04 : Observed →+* Observed :=
  eval₂Hom C ![d+a,b,c-d,d+b*a,f-d,k]

/-- Read (a,b,c,d,f,k) as (y,b,t,p,v,w) in the BC chart. -/
def chart5 : Observed →+* Observed :=
  eval₂Hom C ![a-d,b,c+d,b*a-d,f+d,k+d]

def undo (v : Fin 6 → Observed) : Observed →+* RationalFunctions :=
  eval₂Hom (emb.comp C) (fun j => emb (v j) / emb s)

lemma undo_clear (v : Fin 6 → Observed) (j : Fin 6) :
    Cleared emb (undo v) s 1 (X j) := by
  refine ⟨1,v j,?_,one_dvd _⟩
  rw [pow_one,undo,eval₂Hom_X']
  exact (mul_div_cancel₀ _ (emb_nonzero s_ne)).symm

def v04 : Fin 6 → Observed :=
  ![d-a,b*s,b*a-d+s*c,b*a-d,b*a-d+s*f,k*s]

def v5 : Fin 6 → Observed :=
  let P := d-b*a
  ![a*s+P,b*s,c*s-P,P,f*s-P,k*s-P]

def inverse04 : Chart chart04 where
  back := undo v04
  coeff := by intro z; simp [undo]
  clear := undo_clear _
  fixed := by simp [chart04,s,b]
  inverse := by
    apply ringHom_ext
    · intro z
      simp [chart04,undo]
    intro j
    have hs : emb (X (1 : Fin 6)) - 1 ≠ 0 := by
      simpa [s,b] using emb_nonzero s_ne
    fin_cases j <;> simp [chart04,undo,v04,s,a,b,c,d,f,k] <;> field_simp <;> ring

def inverse5 : Chart chart5 where
  back := undo v5
  coeff := by intro z; simp [undo]
  clear := undo_clear _
  fixed := by simp [chart5,s,b]
  inverse := by
    apply ringHom_ext
    · intro z
      simp [chart5,undo]
    intro j
    have hs : emb (X (1 : Fin 6)) - 1 ≠ 0 := by
      simpa [s,b] using emb_nonzero s_ne
    fin_cases j <;> simp [chart5,undo,v5,s,a,b,c,d,f,k] <;> field_simp <;> ring

def H0 : Observed := b*f^3-d*c^2
def H4 : Observed := (3*k+2*d)*c^6-3*b*f^3*c^4-a*b^3*f^6
def H5 : Observed := a*k^3-d*f^3

private lemma chart_nums :
    chart04 numeratorCubic = s*d ∧ chart04 numeratorT = s*c ∧ chart04 numeratorR = s*f ∧
    chart04 numeratorSmall = s*a := by
  simp [chart04,numeratorSmall,numeratorT,numeratorCubic,numeratorR,s,a,b,c,d,f]
  repeat' first | constructor | ring1

lemma chart0_eq : chart04 numerator0 = s^3 * H0 := by
  obtain ⟨hn,ht,hr,_⟩ := chart_nums
  have hb : chart04 b = b := by simp [chart04,b]
  rw [numerator0,map_sub,map_mul,map_pow,map_mul,map_pow,hb,hn,ht,hr,H0]
  ring

lemma chart4_eq : chart04 numerator4 = s^7 * H4 := by
  obtain ⟨hn,ht,hr,hy⟩ := chart_nums
  have hb : chart04 b = b := by simp [chart04,b]
  have hk : chart04 k = k := by simp [chart04,k]
  simp only [numerator4,map_sub,map_mul,map_pow,map_add,map_ofNat,hb,hn,ht,hr,hy,hk,
    inverse04.fixed,H4]
  ring

lemma chart5_eq : chart5 numerator5 = s^4 * H5 := by
  simp [numerator5,chart5,s,a,b,d,f,k,H5]
  ring

end QuintetIdeals
