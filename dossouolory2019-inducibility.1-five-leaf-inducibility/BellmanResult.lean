module
public import BellmanNumbers
public import BellmanBoxSound
public import Certificate
@[expose] public section
noncomputable section
namespace FiveLeaf.Bellman

theorem data_mesh : Mesh (posAt proofData) (valAt proofData) 1069 := by
  let q := proofData
  let n := 1069
  have np : 0<n := by decide
  have dp : 0<(q.d:ℝ) := by norm_num [q,proofData]
  have vp : 0<(q.v:ℝ) := by norm_num [q,proofData]
  have beginZ : (q.get 0).pos=0 := by decide +kernel
  have endZ : (q.get n).pos=q.d := by decide +kernel
  have z0 : posAt q 0=0 := by simp [posAt,beginZ]
  have z1 : posAt q n=1 := by simp [posAt,endZ,dp.ne']
  have inputs (i : ℕ) (h : i≤n) := List.all_eq_true.mp check_nodes i (List.mem_range.mpr (show i<1070 by dsimp [n] at h;omega))
  have increasing (i : ℕ) (h : i<n) : (q.get i).pos<(q.get (i+1)).pos := by
    have v := inputs i h.le
    simp only [nodesOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at v
    exact v.1.2.resolve_left (not_le_of_gt h)
  have grid : ConvexGrid (posAt q) (valAt q) n := by
    constructor
    · intro i si;unfold posAt
      exact div_lt_div_of_pos_right (by exact_mod_cast increasing i si) dp
    · intro i si
      have c := inputs i (by omega)
      simp only [nodesOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
      have ok := c.2.resolve_left (not_le_of_gt si)
      simp only [slopesOK,decide_eq_true_eq] at ok
      have v0 : 0<((q.get (i+1)).pos:ℝ)-(q.get i).pos := sub_pos.mpr (by exact_mod_cast increasing i (by omega))
      have v1 : 0<((q.get (i+2)).pos:ℝ)-(q.get (i+1)).pos := sub_pos.mpr (by exact_mod_cast increasing (i+1) si)
      have realOk : (((q.get (i+1)).ordinate:ℝ)-(q.get i).ordinate)*((q.get (i+2)).pos-(q.get (i+1)).pos) ≤
          (((q.get (i+2)).ordinate:ℝ)-(q.get (i+1)).ordinate)*((q.get (i+1)).pos-(q.get i).pos) := by exact_mod_cast ok
      unfold slope valAt posAt
      repeat rw [←sub_div]
      have pp0 := div_pos v0 dp
      have pp1 := div_pos v1 dp
      rw [div_le_div_iff₀ pp0 pp1]
      field_simp;exact realOk
  refine ⟨np,z0,z1,grid.increasing,?_,?_⟩
  · intro i si
    have c := inputs i si
    simp only [nodesOK,Bool.and_eq_true,decide_eq_true_eq] at c
    have good : (q.v:ℝ)*(q.get i).pos*(6*q.d+(q.get i).pos)^4 ≤
        16*(q.get i).ordinate*(q.d:ℝ)^5 := by exact_mod_cast c.1.1
    change exitReward (posAt q i) ≤ valAt q i
    unfold exitReward posAt valAt
    apply (mul_le_mul_iff_of_pos_right (show 0<16*(q.d:ℝ)^5*q.v by positivity)).mp
    field_simp [dp.ne',vp.ne'];nlinarith only [good]
  · intro i si j sj t lo hi
    let b := (i-1)/32
    have bn : b<34 := by dsimp [b,n] at *;omega
    have ck := checked_slabs b bn
    have dom := checkBox_sound q n np dp vp grid z0 z1 25 (32*b+1) (min (32*b+32) n) 0 n
      (hints b) (min_le_right ..) le_rfl ck
    apply dom i (by dsimp [b];omega) (by dsimp [b];omega) j (by omega) (by omega) sj t lo hi

theorem rational_upper : FiveLeaf.inducibility ≤ (4153934759454101:ℝ)/16807000000000000 := by
  have value : (proofData.get 1069).ordinate=1752934759454101 := by decide +kernel
  apply le_trans (checked_bound proofData 1069 data_mesh) (le_of_eq ?_)
  rw [valAt,value]
  change 1/7+(10/16807)*((1752934759454101:ℝ)/10000000000000)=_
  norm_num

theorem enclosure : (24715502760578219:ℝ)/10^17 < FiveLeaf.inducibility ∧
    FiveLeaf.inducibility < (24715504013:ℝ)/10^11 := by
  refine ⟨FiveLeaf.decimal_lower,lt_of_le_of_lt rational_upper ?_⟩
  norm_num

#print axioms enclosure

end FiveLeaf.Bellman
