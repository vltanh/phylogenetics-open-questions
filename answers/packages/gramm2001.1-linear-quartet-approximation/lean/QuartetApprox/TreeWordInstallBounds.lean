module
public import QuartetApprox.TreeWordInstallData
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Fixed

def nodes : Tree Nat → Nat
  | .tip _ => 1
  | .fork l r => 1+nodes l+nodes r

theorem nodes_pos (t : Tree Nat) : 0<nodes t := by cases t <;> simp only [nodes] <;> omega

theorem edgeNames_length (t : Tree Nat) : (edgeNames t).length=nodes t := by
  induction t with
  | tip x => rfl
  | fork l r ihl ihr => simp only [edgeNames,nodes,List.length_cons,List.length_append,ihl,ihr]; omega

def evaluate (label : Nat → Nat) (localAt : Nat → Tree Nat) : Tree Nat → Nat → Tree Nat
  | .tip x,k => plug (.tip (label x)) (localAt k)
  | .fork l r,k => plug (.fork (evaluate label localAt l (k+1))
      (evaluate label localAt r (k+1+nodes l))) (localAt k)

def outBound (L : Nat) : Tree Nat → Nat
  | .tip _ => L*(L+3)
  | .fork l r => L*(outBound L l+outBound L r+2)

def reserve (L : Nat) : Tree Nat → Nat
  | .tip x => outBound L (.tip x)+L+3
  | .fork l r => reserve L l+2*outBound L l+1+reserve L r+
      (outBound L l+outBound L r+1)+outBound L (.fork l r)

theorem out_le_reserve (L : Nat) (t : Tree Nat) : outBound L t≤reserve L t := by
  cases t <;> simp only [reserve] <;> omega

theorem input_le_reserve (L : Nat) (t : Tree Nat) : L+3≤reserve L t := by
  induction t with
  | tip x => simp only [reserve]; omega
  | fork l r ihl ihr => simp only [reserve]; omega

set_option maxHeartbeats 3000000 in
theorem evaluate_length (label : Nat → Nat) (localAt : Nat → Tree Nat) (L : Nat) (t : Tree Nat) (k : Nat)
    (anchors : ∀ x∈labels t,label x≤L)
    (localBound : ∀ j,k≤ j → j<k+nodes t → (outputCode (localAt j)).length≤L) :
    (outputCode (evaluate label localAt t k)).length≤outBound L t := by
  induction t generalizing k with
  | tip x =>
    have hx := anchors x (by simp [labels])
    have hl := localBound k (by omega) (by simp [nodes])
    have hp := plug_length (.tip (label x)) (localAt k)
    simp only [evaluate,outBound,outputCode,List.length_cons,List.length_replicate,List.length_append,List.length_nil] at hp ⊢
    nlinarith
  | fork l r ihl ihr =>
    have left := ihl (k+1) (fun x hx => anchors x (by simp [labels,hx]))
      (fun j hlo hhi => localBound j (by omega) (by simp only [nodes]; omega))
    have right := ihr (k+1+nodes l) (fun x hx => anchors x (by simp [labels,hx]))
      (fun j hlo hhi => localBound j (by omega) (by simp only [nodes]; omega))
    have hl := localBound k (by omega) (by have h := nodes_pos (.fork l r); omega)
    have hp := plug_length (.fork (evaluate label localAt l (k+1)) (evaluate label localAt r (k+1+nodes l))) (localAt k)
    simp only [outputCode,List.length_cons,List.length_append] at hp
    simp only [evaluate,outBound]
    nlinarith

def PolyBound (f : Nat → Nat) : Prop := ∃ C d : Nat,∀ L,f L≤C*(L+1)^d

theorem poly_const (c : Nat) : PolyBound (fun _ => c) := ⟨c,0,by simp⟩
theorem poly_id : PolyBound (fun L => L) := ⟨1,1,by simp⟩

theorem poly_add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun L => f L+g L) := by
  obtain ⟨Cf,df,hf⟩ := hf
  obtain ⟨Cg,dg,hg⟩ := hg
  refine ⟨Cf+Cg,df+dg,?_⟩
  intro L
  have hbase : 1≤L+1 := by omega
  have hpf := pow_le_pow_right' hbase (show df≤df+dg by omega)
  have hpg := pow_le_pow_right' hbase (show dg≤df+dg by omega)
  have af := (hf L).trans (Nat.mul_le_mul_left Cf hpf)
  have ag := (hg L).trans (Nat.mul_le_mul_left Cg hpg)
  nlinarith

theorem poly_mul {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun L => f L*g L) := by
  obtain ⟨Cf,df,hf⟩ := hf
  obtain ⟨Cg,dg,hg⟩ := hg
  refine ⟨Cf*Cg,df+dg,?_⟩
  intro L
  calc
    f L*g L≤(Cf*(L+1)^df)*(Cg*(L+1)^dg) := Nat.mul_le_mul (hf L) (hg L)
    _=(Cf*Cg)*(L+1)^(df+dg) := by rw [pow_add]; ring

theorem polynomial_bounds (t : Tree Nat) : PolyBound (fun L => outBound L t) ∧ PolyBound (fun L => reserve L t) := by
  induction t with
  | tip x =>
    have h := poly_mul poly_id (poly_add poly_id (poly_const 3))
    exact ⟨h,poly_add (poly_add h poly_id) (poly_const 3)⟩
  | fork l r ihl ihr =>
    have h := poly_mul poly_id (poly_add (poly_add ihl.1 ihr.1) (poly_const 2))
    refine ⟨h,?_⟩
    exact poly_add (poly_add (poly_add (poly_add (poly_add ihl.2 (poly_mul (poly_const 2) ihl.1))
      (poly_const 1)) ihr.2) (poly_add (poly_add ihl.1 ihr.1) (poly_const 1))) h

end QuartetApprox.TreeWordInstall.Fixed
