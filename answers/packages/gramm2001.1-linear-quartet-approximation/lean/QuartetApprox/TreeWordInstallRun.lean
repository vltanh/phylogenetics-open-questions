module
public import QuartetApprox.TreeWordInstallLeaf
public import QuartetApprox.TreeWordInstallSourceBounds
@[expose] public section
namespace QuartetApprox.TreeWordInstall.FixedProgram
open WordProgram MinCut.Word Fixed

/-- Composition contract for the concrete fork tail. The final installer
supplies its actual save/pop/build/install execution theorem. -/
def TailCorrect : Prop := ∀ (trees : List (Tree Nat)) (k : Nat),k<trees.length →
  ∀ (left right : Tree Nat) (rest : List Bool) (file : RegisterFile 15) (S : Nat),WordBound S file →
  file 2=encodeWords (trees.map outputCode) → file 4=outputCode right →
  file 14=encodeWord (outputCode left)++rest → (outputCode (.fork left right)).length≤S →
  (outputCode (plug (.fork left right) (localAt trees k))).length≤S →
  (forkTail k).Runs (200*(S+1)^2) file (fun out =>
    out 4=outputCode (plug (.fork left right) (localAt trees k)) ∧ WordBound S out ∧ out 14=rest ∧
    ∀ j,j=0 ∨ j=1 ∨ j=2 → out j=file j)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem runs_program (tailCorrect : TailCorrect) (anchors : List Nat) (trees : List (Tree Nat)) (L S : Nat)
    (t : Tree Nat) (k : Nat) (file : RegisterFile 15) (size : WordBound S file)
    (anchorInput : file 1=encodeWords (anchors.map TreeWordRelabel.unary))
    (localInput : file 2=encodeWords (trees.map outputCode))
    (valid : ∀ x∈labels t,x<anchors.length) (covered : k+nodes t≤trees.length)
    (anchorBounds : ∀ y∈anchors,y≤L) (localBounds : ∀ u∈trees,(outputCode u).length≤L)
    (room : (file 14).length+reserve L t≤S) :
    (program t k).Runs (1000*nodes t*(S+1)^2) file (fun out =>
      out 4=outputCode (evaluate (anchorAt anchors) (localAt trees) t k) ∧ WordBound S out ∧ Node.Saved file out) := by
  induction t generalizing k file with
  | tip x =>
    have hx := valid x (by simp [labels])
    have hk : k<trees.length := by simp only [nodes] at covered; omega
    simpa only [program,State,Control,nodes,Nat.mul_one] using
      leaf_runs anchors trees x k L S file size anchorInput localInput hx hk anchorBounds localBounds room
  | fork l r ihl ihr =>
    let leftTree := evaluate (anchorAt anchors) (localAt trees) l (k+1)
    let rightTree := evaluate (anchorAt anchors) (localAt trees) r (k+1+nodes l)
    have validL : ∀ x∈labels l,x<anchors.length := fun x hx => valid x (by simp [labels,hx])
    have validR : ∀ x∈labels r,x<anchors.length := fun x hx => valid x (by simp [labels,hx])
    have coveredL : k+1+nodes l≤trees.length := by simp only [nodes] at covered; omega
    have coveredR : k+1+nodes l+nodes r≤trees.length := by simpa only [nodes,Nat.add_assoc] using covered
    have rootIndex : k<trees.length := by have h := nodes_pos (.fork l r); omega
    have leftBound : (outputCode leftTree).length≤outBound L l := value_bound anchors trees L l (k+1) validL coveredL anchorBounds localBounds
    have rightBound : (outputCode rightTree).length≤outBound L r := value_bound anchors trees L r (k+1+nodes l) validR coveredR anchorBounds localBounds
    have roomLeft : (file 14).length+reserve L l≤S := by simp only [reserve] at room; omega
    have belowSpace : (outputCode (.fork leftTree rightTree)).length≤S := by
      simp only [outputCode,List.length_cons,List.length_append]
      simp only [reserve] at room
      omega
    have resultSpace : (outputCode (plug (.fork leftTree rightTree) (localAt trees k))).length≤S := by
      have h := value_bound anchors trees L (.fork l r) k valid covered anchorBounds localBounds
      have h' := out_le_reserve L (.fork l r)
      change (outputCode (evaluate (anchorAt anchors) (localAt trees) (.fork l r) k)).length≤S
      omega
    have run : (program (.fork l r) k).Runs
        (1000*nodes l*(S+1)^2+(15*(S+1)+(1000*nodes r*(S+1)^2+200*(S+1)^2+1)+1)+1) file
        (fun out => out 4=outputCode (evaluate (anchorAt anchors) (localAt trees) (.fork l r) k) ∧ WordBound S out ∧ Node.Saved file out) := by
      apply runs_sequence (program l (k+1)) _ (1000*nodes l*(S+1)^2)
        (15*(S+1)+(1000*nodes r*(S+1)^2+200*(S+1)^2+1)+1)
      apply (ihl (k+1) file size anchorInput localInput validL coveredL roomLeft).post
      intro left hl
      have stackBefore : left 14=file 14 := hl.2.2 14 (Or.inr (Or.inr (Or.inr rfl)))
      have pushSpace : (encodeWord (outputCode leftTree)++left 14).length≤S := by
        rw [stackBefore,List.length_append,encodeWord_length]
        simp only [reserve] at room
        omega
      apply runs_sequence (StackPush.program pushSlots) _ (15*(S+1)) (1000*nodes r*(S+1)^2+200*(S+1)^2+1)
      apply (StackPush.runs_program pushSlots pushSlots_injective (outputCode leftTree) (left 14) left S hl.2.1 hl.1 rfl pushSpace).post
      intro pushed hp
      have pushedSource (j : Fin 16) (hj : j=0 ∨ j=1 ∨ j=2) : pushed j=file j := by
        have hkeep : Node.keep j := by rcases hj with rfl|rfl|rfl <;> simp [Node.keep]
        exact (hp.2.2.2.2 j (by rcases hj with rfl|rfl|rfl <;> decide)).trans (hl.2.2 j hkeep)
      have pushedAnchors : pushed 1=encodeWords (anchors.map TreeWordRelabel.unary) := (pushedSource 1 (Or.inr (Or.inl rfl))).trans anchorInput
      have pushedLocals : pushed 2=encodeWords (trees.map outputCode) := (pushedSource 2 (Or.inr (Or.inr rfl))).trans localInput
      have roomRight : (pushed 14).length+reserve L r≤S := by
        have stack : pushed 14=encodeWord (outputCode leftTree)++left 14 := hp.2.1
        rw [stack,stackBefore,List.length_append,encodeWord_length]
        simp only [reserve] at room
        omega
      apply runs_sequence (program r (k+1+nodes l)) (forkTail k) (1000*nodes r*(S+1)^2) (200*(S+1)^2)
      apply (ihr (k+1+nodes l) pushed hp.2.2.2.1 pushedAnchors pushedLocals validR coveredR roomRight).post
      intro right hr
      have rightLocals : right 2=encodeWords (trees.map outputCode) :=
        (hr.2.2 2 (Or.inr (Or.inr (Or.inl rfl)))).trans pushedLocals
      have stack : right 14=encodeWord (outputCode leftTree)++left 14 :=
        (hr.2.2 14 (Or.inr (Or.inr (Or.inr rfl)))).trans hp.2.1
      apply (tailCorrect trees k rootIndex leftTree rightTree (left 14) right S hr.2.1 rightLocals hr.1 stack belowSpace resultSpace).post
      intro out ho
      refine ⟨ho.1,ho.2.1,?_⟩
      intro j hj
      rcases hj with h0|h1|h2|h14
      · subst j
        exact (ho.2.2.2 0 (Or.inl rfl)).trans ((hr.2.2 0 (Or.inl rfl)).trans (pushedSource 0 (Or.inl rfl)))
      · subst j
        exact (ho.2.2.2 1 (Or.inr (Or.inl rfl))).trans ((hr.2.2 1 (Or.inr (Or.inl rfl))).trans (pushedSource 1 (Or.inr (Or.inl rfl))))
      · subst j
        exact (ho.2.2.2 2 (Or.inr (Or.inr rfl))).trans ((hr.2.2 2 (Or.inr (Or.inr (Or.inl rfl)))).trans (pushedSource 2 (Or.inr (Or.inr rfl))))
      · subst j
        exact ho.2.2.1.trans stackBefore
    apply run.mono
    simp only [nodes]
    nlinarith

end QuartetApprox.TreeWordInstall.FixedProgram
