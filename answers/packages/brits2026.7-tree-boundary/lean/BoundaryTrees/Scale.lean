module

public import BoundaryTrees.Channels
public import BoundaryTrees.Tree

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {D : Law} {f g r : Spectrum} {model : Model}

lemma upper_ne {h : Character} (s : upperKimura h) : h ≠ 0 := by
  rcases s with e|e <;> rw [e] <;> decide

lemma shrink_shape (c : ℝ) (w : modelEqualities model f) :
    modelEqualities model (shrink f c) := by
  cases model with
  | JC => exact fun h k a b => by simp only [shrink,ite_eq_right a,ite_eq_right b,w h k a b]
  | K2P => exact fun h k a b => by simp only [shrink,ite_eq_right (upper_ne a),ite_eq_right (upper_ne b),w h k a b]
  | K3P => trivial

lemma quotient_shape (u : modelEqualities model f) (v : modelEqualities model g)
    (eq : ∀ h, r h = f h / g h) : modelEqualities model r := by
  cases model with
  | JC => exact fun h k a b => by rw [eq,eq,u h k a b,v h k a b]
  | K2P => exact fun h k a b => by rw [eq,eq,u h k a b,v h k a b]
  | K3P => trivial

lemma shrink_range (D : Law) (u : positiveNormalized r) (w : modelEqualities D.model r) :
    ∃ b : ℝ, 0 < b ∧ ∀ c : ℝ, 0 < c → c ≤ b → D.accepts (shrink r c) := by
  obtain ⟨i,_,low⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨y,_,high⟩ := exists_max_image univ r univ_nonempty
  have m := u.2 i
  have n := u.2 y
  refine ⟨min (1/2 / r y) (r i / (r y * r y)),lt_min (by positivity) (by positivity),?_⟩
  intro c pos bound
  have sm := (le_div_iff₀ n).mp (le_min_iff.mp bound).1
  have mul := (le_div_iff₀ (mul_pos n n)).mp (le_min_iff.mp bound).2
  have p (h) : 0 < shrink r c h := by
    unfold shrink
    split
    · exact zero_lt_one
    exact mul_pos pos (u.2 h)
  have t (h) (nz : h ≠ 0) : shrink r c h ≤ 1/2 := by
    rw [shrink,ite_eq_right nz]
    exact (mul_le_mul_of_nonneg_left (high h (mem_univ _)) pos.le).trans sm
  have z : shrink r c 0 = 1 := by simp [shrink]
  refine ⟨⟨⟨z,p⟩,?_,shrink_shape c w,?_⟩,fun _ h n => (t h n).trans_lt (by norm_num)⟩
  · intro h
    by_cases zero : h = 0
    · exact le_of_eq (zero ▸ z)
    exact (t h zero).trans (by norm_num)
  intro h j k hn jn kn _ _ _
  refine ⟨by linarith [p h,t j jn,t k kn],fun _ => ?_⟩
  simp only [shrink,ite_eq_right hn,ite_eq_right jn,ite_eq_right kn]
  calc c * r j * (c * r k)
    _ = c * (c * (r j * r k)) := by ring
    _ ≤ c * (c * (r y * r y)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (high j (mem_univ _)) (high k (mem_univ _)) (u.2 k).le n.le) pos.le) pos.le
    _ ≤ c * r h := mul_le_mul_of_nonneg_left (mul.trans (low h (mem_univ _))) pos.le

/-- `lem:scale` A positive normalized ratio of spectra on a shared free split is feasible
precisely under the model equalities, even with strict continuous-time parameters. -/
theorem Proof.scale (D : Law) (r : Spectrum) (p : positiveNormalized r) :
    (∃ f g : Spectrum, D.accepts f ∧ D.accepts g ∧ ∀ h, f h = r h * g h) ↔
      modelEqualities D.model r := by
  constructor
  · rintro ⟨f,g,v,w,e⟩
    exact quotient_shape v.1.2.2.1 w.1.2.2.1 (fun h =>
      (eq_div_iff (w.1.1.2 h).ne').mpr (e h).symm)
  intro u
  obtain ⟨a,i,j⟩ := shrink_range D p u
  obtain ⟨b,k,l⟩ := shrink_range D normalized_id (allowed_id D.model D.ctmc).2.2.1
  have m := lt_min i k
  exact ⟨_,_,j _ m (min_le_left ..),l _ m (min_le_right ..),
    fun h => by by_cases n : h = 0 <;> simp [n,shrink,identity,p.1,mul_comm]⟩

end
end BoundaryTrees
