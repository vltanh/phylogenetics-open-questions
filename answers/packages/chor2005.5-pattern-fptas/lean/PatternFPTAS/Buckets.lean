import PatternFPTAS.Kernel
noncomputable section
open scoped BigOperators
namespace PatternFPTAS

lemma base_bounds (hH : 2 ≤ H) : 0 < base H ∧ base H < 1 := by
  rcases eta_bounds hH with ⟨he,he1⟩
  unfold base
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).2 (by linarith)

-- TARGET bucket_bracket
theorem bucket_bracket (ha : 0 < a) (ha1 : a ≤ 1)
    (hx0 : a^B ≤ x) (hx1 : x ≤ 1) :
    a*x ≤ a^(bucket B a x) ∧ a^(bucket B a x) ≤ x := by
  have hex : ∃ z : ℕ, z ≤ B ∧ a^z ≤ x := ⟨B,le_rfl,hx0⟩
  simp only [bucket,dif_pos hex]
  have hs := Nat.find_spec hex
  refine ⟨?_,hs.2⟩
  by_cases hz : Nat.find hex = 0
  · simp only [hz,pow_zero]
    calc a*x ≤ a*1 := mul_le_mul_of_nonneg_left hx1 ha.le
         _ ≤ 1 := by simpa using ha1
  · have hz1 : 1 ≤ Nat.find hex := by omega
    have hprev : x < a^(Nat.find hex-1) := by
      by_contra h
      have hp : a^(Nat.find hex-1) ≤ x := le_of_not_gt h
      have hmin := Nat.find_min' hex ⟨by omega,hp⟩
      omega
    calc
      a*x ≤ a*(a^(Nat.find hex-1)) :=
        mul_le_mul_of_nonneg_left hprev.le ha.le
      _ = a^(Nat.find hex) := by
        rw [← pow_succ',Nat.sub_add_cancel hz1]

lemma bucket_le (hx : a^B ≤ x) : bucket B a x ≤ B := by
  have hex : ∃ z : ℕ, z ≤ B ∧ a^z ≤ x := ⟨B,le_rfl,hx⟩
  simp only [bucket,dif_pos hex]
  exact (Nat.find_spec hex).1

-- TARGET bin_depth_sufficient
theorem bin_depth_sufficient (hr : 0 < r) (hH : 2 ≤ H) (E : ℕ) :
    (base H)^(binDepth r H E) ≤ (eta H / r)^(E+1) := by
  have he := (eta_bounds hH).1
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have heq : (H : ℝ)*eta H = 1 := by unfold eta; field_simp
  have hBern := one_add_mul_le_pow (show (-2 : ℝ) ≤ eta H by linarith) H
  rw [heq] at hBern
  have hB : (2 : ℝ) ≤ (1+eta H)^H := by linarith
  let L := Nat.log 2 (r*H)+1
  have hLnat : r*H ≤ 2^L :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r*H)).le
  have hL : (r : ℝ)*H ≤ (2 : ℝ)^L := by exact_mod_cast hLnat
  have hblock : (r : ℝ)*H ≤ (1+eta H)^(H*L) := by
    calc
      (r : ℝ)*H ≤ (2 : ℝ)^L := hL
      _ ≤ ((1+eta H)^H)^L := pow_le_pow_left₀ (by norm_num) hB L
      _ = (1+eta H)^(H*L) := (pow_mul _ _ _).symm
  have hpower : ((r : ℝ)*H)^(E+1) ≤ (1+eta H)^(binDepth r H E) := by
    have hh := pow_le_pow_left₀ (mul_nonneg hr0.le hH0.le) hblock (E+1)
    rw [← pow_mul] at hh
    convert hh using 2 <;> simp [binDepth,L,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  calc
    (base H)^(binDepth r H E) = 1/((1+eta H)^(binDepth r H E)) := by
      simp [base,one_div_pow]
    _ ≤ 1/(((r : ℝ)*H)^(E+1)) :=
      one_div_le_one_div_of_le (by positivity) hpower
    _ = (eta H/r)^(E+1) := by
      rw [← one_div_pow]
      congr 1
      unfold eta
      field_simp

lemma trim_subset {β γ : Type} (key : β → γ) (s : Finset β) :
    trim key s ⊆ s := by
  classical
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨z,hz,rfl⟩
  exact (Classical.choose_spec (Finset.mem_image.mp z.property)).1

lemma trim_coverage {β γ : Type} (key : β → γ) (s : Finset β)
    (x : β) (hx : x ∈ s) : ∃ y ∈ trim key s, key y = key x := by
  classical
  let z : {z // z ∈ s.image key} := ⟨key x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  let y := Classical.choose (Finset.mem_image.mp z.property)
  refine ⟨y,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨z,Finset.mem_attach _ _,rfl⟩
  · exact (Classical.choose_spec (Finset.mem_image.mp z.property)).2

-- TARGET trim_card_bound
theorem trim_card_bound {β γ : Type} [Fintype γ] (key : β → γ) (s : Finset β) :
    (trim key s).card ≤ Fintype.card γ := by
  classical
  calc
    (trim key s).card ≤ (s.image key).attach.card := Finset.card_image_le
    _ = (s.image key).card := Finset.card_attach
    _ ≤ Fintype.card γ := Finset.card_le_univ _

lemma same_key_domination (hH : 2 ≤ H)
    (hx : ∀ j a, (base H)^B ≤ x j a ∧ x j a ≤ 1)
    (hy : ∀ j a, (base H)^B ≤ y j a ∧ y j a ≤ 1)
    (hkey : msgKey H B x = msgKey H B y) : dominates (base H) y x := by
  rcases base_bounds hH with ⟨ha,ha1⟩
  intro j a
  have hk : bucket B (base H) (x j a) = bucket B (base H) (y j a) :=
    congrArg Fin.val (congrFun (congrFun hkey j) a)
  calc
    base H*x j a ≤ (base H)^(bucket B (base H) (x j a)) :=
      (bucket_bracket ha ha1.le (hx j a).1 (hx j a).2).1
    _ = (base H)^(bucket B (base H) (y j a)) := by rw [hk]
    _ ≤ y j a := (bucket_bracket ha ha1.le (hy j a).1 (hy j a).2).2

lemma raw_mem_iff {l r : Tree k q} (H : ℕ) (L : Finset (Cfg l)) (R : Finset (Cfg r))
    (u : ℝ) (p : Cfg l) (v : ℝ) (s : Cfg r) :
    (u,p,v,s) ∈ raw H L R ↔
      u ∈ edgeGrid H ∧ p ∈ L ∧ v ∈ edgeGrid H ∧ s ∈ R := by
  classical
  let flatten : (ℝ × Cfg l) × (ℝ × Cfg r) → ℝ × Cfg l × ℝ × Cfg r :=
    fun z => (z.1.1, z.1.2, z.2.1, z.2.2)
  let pairs := (edgeGrid H ×ˢ L) ×ˢ (edgeGrid H ×ˢ R)
  change (u, p, v, s) ∈ @Finset.image _ _ (Classical.decEq _) flatten pairs ↔ _
  rw [@Finset.mem_image _ _ (Classical.decEq _) flatten pairs _]
  constructor
  · rintro ⟨⟨⟨u', p'⟩, v', s'⟩, hx, hx'⟩
    change (u', p', v', s') = (u, p, v, s) at hx'
    cases hx'
    simpa [pairs, Finset.mem_product, and_assoc] using hx
  · intro hx
    exact ⟨((u, p), v, s), by simpa [pairs, Finset.mem_product, and_assoc], rfl⟩

lemma forks_le_edges (t : Tree k r) : forks t ≤ edges t := by
  induction t with
  | leaf x => simp [forks,edges]
  | fork l r ihl ihr => simp only [forks,edges]; omega

end PatternFPTAS
