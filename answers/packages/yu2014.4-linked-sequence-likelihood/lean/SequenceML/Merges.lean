module

public import SequenceML.Spectrum
public import SequenceML.Transform

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s : ℕ} {P : Type}


lemma head_length (a : Block n) (F : Forest n) : (mergeHead a F).length = F.length := by
  induction F with
  | nil => rfl
  | cons _ _ h => simp [mergeHead,h]

lemma head_event (r : Alignment n s) (a : Block n) {F G : Forest n}
    (h : G ∈ mergeHead a F) :
    G.length = F.length ∧ spent r G ≤ degree r a + spent r F := by
  induction F generalizing G with
  | nil => simp [mergeHead] at h
  | cons b F ih =>
    simp only [mergeHead,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨H,t,rfl⟩
    · have t := degree_add r a b; simp [spent]; omega
    · obtain ⟨g,j⟩ := ih t
      unfold spent at *
      simp only [List.map_cons,List.sum_cons,List.length_cons,g]
      exact ⟨trivial,by omega⟩

/-- `lem:merge` There is one option per unordered pair. Each coalescence reduces length and cannot increase total degree. -/
theorem Proof.merger_bound {n s : ℕ} (r : Alignment n s) (F : Forest n) :
    (mergers F).length = count F ∧
    ∀ G ∈ mergers F, G.length+1 = F.length ∧ 0 < G.length ∧ spent r G ≤ spent r F := by
  induction F with
  | nil => simp [mergers,count]
  | cons b F ih =>
    refine ⟨?_,?_⟩
    · rw [mergers,List.length_append,List.length_map,ih.1,head_length]
      simp [count,Nat.choose_succ_succ]
    intro G e
    simp only [mergers,List.mem_append,List.mem_map] at e
    rcases e with g | ⟨H,h,rfl⟩
    · have u := head_event r b g
      have a : 0 < F.length := by cases F <;> simp_all [mergeHead]
      simpa [spent,u.1,a] using u.2
    · obtain ⟨g,_,u⟩ := ih.2 H h
      simp [spent] at u ⊢
      exact ⟨g,u⟩

/-- `lem:strict` The combined coalescence and mutation exponent drops strictly after each merger. -/
theorem Proof.hazard_drop {n s : ℕ} (c : Clock) (r : Alignment n s) (F G : Forest n)
    (h : G ∈ mergers F) : hazard c r G < hazard c r F := by
  obtain ⟨d,p,k⟩ := (Proof.merger_bound r F).2 G h
  have t : count G < count F := by
    unfold count;rw [←d,Nat.choose_succ_succ,Nat.choose_one_right];exact Nat.lt_add_of_pos_left p
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left t c.pos) (Nat.mul_le_mul_left _ k)

lemma below_lift {m : Spectrum P} {a b : ℕ} (D : ℕ) (z : b < a) (h : below b m) :
    below a (liftTerms D a m) := by
  intro q t
  obtain ⟨p,g,f⟩ := List.mem_flatMap.mp t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with rfl|rfl
  · exact (h _ g).trans z.le
  · exact le_rfl

/-- `lem:span` All powers at a forest are bounded by its combined exponent. -/
theorem Proof.spectrum_bound {n s : ℕ} {P : Type} (c : Clock) (r : Alignment n s)
    (B : Forest n → Poly P) (k : ℕ) (F : Forest n) :
    below (hazard c r F) (expandEdge c r B k F) := by
  induction k generalizing F with
  | zero => simp [below,expandEdge]
  | succ k ih =>
    intro p e
    rw [expandEdge,List.mem_cons] at e
    rcases e with rfl|u
    · exact le_rfl
    obtain ⟨G,g,t⟩ := List.mem_flatMap.mp u
    exact below_lift _ (Proof.hazard_drop c r F G g) (ih G) _ t

lemma segment_exp (c : Clock) (r : Alignment n s) (F : Forest n) (t : ℝ) (tr : Trace n) :
    moment r (segment c F t tr) = Real.exp (-(spent r F : ℝ)*(c.speed*t))*moment r tr := by
  induction F with
  | nil => simp [spent,segment]
  | cons b F h =>
    have u : moment r (segment c (b :: F) t tr) =
        Real.exp (-(degree r b : ℝ)*(c.speed*t))*moment r (segment c F t tr) := rfl
    rw [u,h,←mul_assoc,←Real.exp_add]
    simp only [spent,List.map_cons,List.sum_cons,Nat.cast_add,neg_add,add_mul]

/-- `lem:survive` Survival times the joint moment gives the combined attenuation. -/
theorem Proof.segment_weight {n s : ℕ} (c : Clock) (r : Alignment n s) (F : Forest n) (t : ℝ)
    (tr : Trace n) : survival F t * moment r (segment c F t tr) =
    Real.exp (-((hazard c r F : ℝ)/c.D)*t)*moment r tr := by
  rw [segment_exp,survival,←mul_assoc,←Real.exp_add]
  have d : (c.D:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt c.pos
  simp only [hazard,Clock.speed,Nat.cast_add,Nat.cast_mul]
  congr 2
  field_simp
  ring

end
end SequenceML
