module
public import ObstructionCheck
import Mathlib.Tactic
@[expose] public section
namespace UniversalHeight.Obstruction
-- A separate kernel reduction per budget bounds the memory needed to replay the certificate.
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem layer0 : layer 0=true := by decide +kernel
theorem layer1 : layer 1=true := by decide +kernel
theorem layer2 : layer 2=true := by decide +kernel
theorem layer3 : layer 3=true := by decide +kernel
theorem layer4 : layer 4=true := by decide +kernel
theorem layer5 : layer 5=true := by decide +kernel
theorem layer6 : layer 6=true := by decide +kernel
theorem layer7 : layer 7=true := by decide +kernel
theorem layer8 : layer 8=true := by decide +kernel
theorem layer9 : layer 9=true := by decide +kernel
theorem layer10 : layer 10=true := by decide +kernel
theorem layer11 : layer 11=true := by decide +kernel
theorem layer12 : layer 12=true := by decide +kernel
theorem layer13 : layer 13=true := by decide +kernel
theorem layer14 : layer 14=true := by decide +kernel
theorem layer15 : layer 15=true := by decide +kernel
theorem layer16 : layer 16=true := by decide +kernel
theorem layer17 : layer 17=true := by decide +kernel
theorem layer18 : layer 18=true := by decide +kernel
theorem layer19 : layer 19=true := by decide +kernel
theorem layer20 : layer 20=true := by decide +kernel
theorem layer21 : layer 21=true := by decide +kernel
theorem layer22 : layer 22=true := by decide +kernel
theorem layer23 : layer 23=true := by decide +kernel
theorem layer24 : layer 24=true := by decide +kernel
theorem layer25 : layer 25=true := by decide +kernel
theorem layer26 : layer 26=true := by decide +kernel
theorem layer27 : layer 27=true := by decide +kernel
theorem layer28 : layer 28=true := by decide +kernel
theorem checked_layers (n : Nat) (h : n≤28) : layer n=true := by
  interval_cases n
  · exact layer0
  · exact layer1
  · exact layer2
  · exact layer3
  · exact layer4
  · exact layer5
  · exact layer6
  · exact layer7
  · exact layer8
  · exact layer9
  · exact layer10
  · exact layer11
  · exact layer12
  · exact layer13
  · exact layer14
  · exact layer15
  · exact layer16
  · exact layer17
  · exact layer18
  · exact layer19
  · exact layer20
  · exact layer21
  · exact layer22
  · exact layer23
  · exact layer24
  · exact layer25
  · exact layer26
  · exact layer27
  · exact layer28
end UniversalHeight.Obstruction
