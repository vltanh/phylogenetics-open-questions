module
public import TieLimit
public import TreeLikelihood

@[expose] public noncomputable section
namespace NeighborGradient
open Filter Finset DecoderFibres.NJ
open scoped Topology

def averageAt (hard : Bool) (β : ℝ) (s : Finset Pair) (q f : Pair→ℝ) :=
  if hard then uniform (best s q) f else mix s β q f

/-- The sum of the infinitesimal cherry-selection contributions over the tree
of decisions. For hard=true it depends only on tied minimizers and their
directional Q scores; β is ignored. -/
def wallTerm (hard : Bool) (β : ℝ) (reward : List Pair→ℝ) :
    ℕ→List Pair→List ℕ→ℕ→Table ℝ→Table ℝ→ℝ
  | 0,_,_,_,_,_ => 0
  | k+1,rev,live,u,d,v =>
    let s := (pairs live).toFinset
    let q := score live d
    let dq := score live v
    let A := averageAt hard β s q
    let V (p:Pair) := if hard then hardWalk reward k (p::rev) (next live p u) (u+1) (reduce d p u)
      else walk β reward k (p::rev) (next live p u) (u+1) (reduce d p u)
    if s.Nonempty then
      A (fun p=>wallTerm hard β reward k (p::rev) (next live p u) (u+1) (reduce d p u) (reduce v p u))
        -A (fun p=>dq p*V p)+A dq*A V
    else 0

private theorem tangent_split {ι : Type*} (s : Finset ι) (β : ℝ) (q v dq dr c : ι→ℝ) :
    tangent s β q v dq (fun i=>dr i+β*c i) =
      mix s β q dr+β*(mix s β q c - mix s β q (fun i=>dq i*v i)+mix s β q dq*mix s β q v) := by
  have eq : (fun i=>dr i+β*c i-β*dq i*v i)=(fun i=>dr i+β*c i+(-β)*(dq i*v i)) :=
    funext fun _=>by ring
  rw [tangent,eq,mix_add,mix_add,mix_scale,mix_scale]; ring

theorem derivative_split (β : ℝ) (reward vr : List Pair→ℝ) (k rev live u d v) :
    walkTangent β reward vr k rev live u d v =
      walk β vr k rev live u d + β*wallTerm false β reward k rev live u d v := by
  induction k generalizing rev live u d v with
  | zero => simp [walkTangent,walk,wallTerm]
  | succ k ih =>
    simp only [walkTangent,walk,wallTerm,averageAt,Bool.false_eq_true,↓reduceIte]
    split_ifs
    · simp only [ih]; exact tangent_split ..
    · ring

theorem value_and_wall_limit (reward : List Pair→ℝ) (k rev live u d v) :
    FirstOrderLimit (fun β=>walk β reward k rev live u d) (hardWalk reward k rev live u d) ∧
    FirstOrderLimit (fun β=>wallTerm false β reward k rev live u d v) (wallTerm true 0 reward k rev live u d v) := by
  induction k generalizing rev live u d v with
  | zero => exact ⟨FirstOrderLimit.const _,FirstOrderLimit.const _⟩
  | succ k ih =>
    simp only [walk,hardWalk,wallTerm,averageAt,Bool.false_eq_true,↓reduceIte]
    split_ifs with h
    · let s := (pairs live).toFinset
      let q := score live d
      let dq := score live v
      let child (p:Pair) := ih (p::rev) (next live p u) (u+1) (reduce d p u) (reduce v p u)
      have f := mix_firstOrder s h q _ _ (fun i _=>(child i).1)
      exact ⟨f,((mix_firstOrder s h q _ _ (fun i _=>(child i).2)).sub
        (mix_firstOrder s h q _ _ (fun i _=>(FirstOrderLimit.const (dq i)).mul (child i).1))).add
        ((mix_firstOrder s h q _ _ (fun i _=>FirstOrderLimit.const (dq i))).mul f)⟩
    · exact ⟨FirstOrderLimit.const _,FirstOrderLimit.const _⟩

/-- Full two-term cold expansion, even at a genuine decision wall. Thus the
only possible unbounded part of the directional gradient is linear in β. -/
theorem wall_gradient_limit (reward vr : List Pair→ℝ) (k rev live u d v) :
    Tendsto (fun β=>walkTangent β reward vr k rev live u d v -
      (hardWalk vr k rev live u d + β*wallTerm true 0 reward k rev live u d v)) atTop (𝓝 0) := by
  let c := wallTerm true 0 reward k rev live u d v
  have first := (value_and_wall_limit vr k rev live u d v).1.limit.sub
    (tendsto_const_nhds (x:=hardWalk vr k rev live u d))
  have second := (value_and_wall_limit reward k rev live u d v).2.residual
  have eq (β:ℝ) : walkTangent β reward vr k rev live u d v-(hardWalk vr k rev live u d+β*c) =
      (walk β vr k rev live u d-hardWalk vr k rev live u d)+
        β*(wallTerm false β reward k rev live u d v-c) := by rw [derivative_split]; ring
  change Tendsto (fun β=>walkTangent β reward vr k rev live u d v-(hardWalk vr k rev live u d+β*c)) _ _
  simp only [eq]
  simpa [c] using first.add second

/-- Equal directional slopes on the set of tied best joins. This condition
is automatic for a unique choice and for identities of score forms. -/
def StableSlope : ℕ→List ℕ→ℕ→Table ℝ→Table ℝ→Prop
  | 0,_,_,_,_ => True
  | k+1,live,u,d,v =>
    let s := (pairs live).toFinset
    let G := best s (score live d)
    s.Nonempty → (∃ a,∀ i∈G,score live v i=a) ∧
      ∀ p∈G,StableSlope k (next live p u) (u+1) (reduce d p u) (reduce v p u)

theorem regular_wall_zero (reward : List Pair→ℝ) (k rev live u d v)
    (regular : StableSlope k live u d v) : wallTerm true 0 reward k rev live u d v=0 := by
  induction k generalizing rev live u d v with
  | zero => rfl
  | succ k ih =>
    simp only [wallTerm,averageAt,↓reduceIte]
    split_ifs with h
    · let G := best (pairs live).toFinset (score live d)
      obtain ⟨⟨a,eq⟩,sub⟩ := regular h
      have ne : (G.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr (best_nonempty _ _ h)).ne'
      let V (p:Pair) := hardWalk reward k (p::rev) (next live p u) (u+1) (reduce d p u)
      change uniform G _ - uniform G (fun p=>score live v p*V p) +
        uniform G (score live v)*uniform G V=0
      have covariance : (∑ i∈G,score live v i*V i) = a*∑ i∈G,V i := by
        rw [mul_sum]; exact sum_congr rfl (fun i hi=>congrArg (·*V i) (eq i hi))
      have cst : (∑ i∈G,score live v i)=(G.card:ℝ)*a := by
        rw [sum_congr rfl (fun i hi=>eq i hi)]; simp [G]
      unfold uniform
      rw [sum_congr rfl (g:=fun _=>0) (fun i hi=>ih _ _ _ _ _ (sub i hi)),covariance,cst]
      simp only [sum_const_zero,zero_div,zero_sub]
      field_simp; ring
    · rfl

theorem stable_gradient_limit (reward vr : List Pair→ℝ) (k rev live u d v)
    (regular : StableSlope k live u d v) :
    Tendsto (fun β=>walkTangent β reward vr k rev live u d v) atTop (𝓝 (hardWalk vr k rev live u d)) := by
  have h:=wall_gradient_limit reward vr k rev live u d v
  rw [regular_wall_zero reward k rev live u d v regular] at h
  have together := h.add_const (hardWalk vr k rev live u d)
  simpa using together

end NeighborGradient
