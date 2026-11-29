module
public import ScaffoldData
@[expose] public noncomputable section
namespace CompleteQuartets
open Finset

def switchSet {h : ℕ} (b : Bool) : Signs h ≃ Signs h :=
  if b then ⟨compl,compl,compl_compl,compl_compl⟩ else Equiv.refl _

def switches {h : ℕ} (g : Mask) : Four (Signs h) ≃ Four (Signs h) :=
  (switchSet g.1).prodCongr ((switchSet g.2.1).prodCongr ((switchSet g.2.2.1).prodCongr (switchSet g.2.2.2)))

theorem signAt_switch {h r : ℕ} (g : Mask) (s : Four (Signs h)) (x : Position h r) :
    signAt (switches g s) x=move g (tag x) (signAt s x) := by
  cases x with
  | inr i => rfl
  | inl p =>
    obtain ⟨a,i⟩ := p
    fin_cases a <;> simp [signAt,tag,move,switches,at4] <;>
      unfold switchSet <;> split <;> simp_all <;> rfl

theorem abs_parity (g : Mask) : |(productSign g:ℝ)|=1 := by
  rcases g with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [productSign,sgn]

def projector {h : ℕ} (f : Four (Signs h)→ℝ) (s : Four (Signs h)) :=
  mean fun g : Mask=>(productSign g : ℝ)*f (switches g s)

theorem projector_contraction {h : ℕ} (f : Four (Signs h)→ℝ) :
    mean (fun s=>|projector f s|)≤mean (fun s=>|f s|) := by
  calc
    _ ≤ mean (fun s=>mean (fun g : Mask=>|(productSign g : ℝ)*f (switches g s)|)) :=
      mean_mono (fun s=>mean_abs _)
    _ = mean (fun g : Mask=>mean (fun s=>|f (switches g s)|)) := by
      simp only [abs_mul,abs_parity,one_mul]; exact mean_comm _
    _ = _ := by
      calc
        _ = mean (fun _ : Mask=>mean (fun s=>|f s|)) :=
          mean_congr (fun g=>mean_equiv (switches g) (fun s=>|f s|))
        _ = _ := mean_const _

theorem sum_four {T : Type*} [Fintype T] {M : Type*} [AddCommMonoid M] (f : Four T→M) :
    ∑p, f p = ∑a,∑b,∑c,∑d, f (a,b,c,d) := by simp [Fintype.sum_prod_type]

theorem average_four (h : ℕ) (f : Four (Signs h)→ℝ) :
    average h 4 (fun s=>f (s.1,s.2.1,s.2.2.1,s.2.2.2.1))=mean f := by
  rw [mean_prod f]
  simp only [average]
  rw [mean_prod (fun j=>mean fun i=>f (i,j)),mean_prod (fun j=>mean fun i=>mean fun a=>f (a,i,j))]

theorem value_four (h : ℕ) (w : Four (Fin h)→ℝ) (a b c d : Signs h) :
    value h 4 (fun i j k l=>w (i,j,k,l)) (a,b,c,d,()) =
    ∑u,w u*(spin a u.1*spin b u.2.1*spin c u.2.2.1*spin d u.2.2.2) := by
  rw [sum_four]; simp only [value,linear,Finset.sum_mul]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem four_tensor (h : ℕ) (w : Four (Fin h)→ℝ) :
    (alpha h)^4*(∑u,|w u|) ≤
      mean fun s : Four (Signs h)=>|∑u,w u*(spin s.1 u.1*spin s.2.1 u.2.1*spin s.2.2.1 u.2.2.1*spin s.2.2.2 u.2.2.2)| := by
  rw [←average_four]
  convert tensor_bound h 4 (fun i j k l=>w (i,j,k,l)) using 1
  · rw [sum_four]; rfl
  · congr 1; funext s; obtain ⟨a,b,c,d,⟨⟩⟩ := s; rw [value_four]

end CompleteQuartets
