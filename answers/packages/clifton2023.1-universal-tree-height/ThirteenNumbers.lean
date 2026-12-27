module
public import ThirteenData
import Mathlib.Tactic
@[expose] public section
namespace UniversalHeight.Thirteen
open ProfileCertificate
-- A separate kernel reduction per budget bounds the memory needed to replay the certificate.
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem layer0 : layer certificate 0=true := by decide +kernel
theorem layer1 : layer certificate 1=true := by decide +kernel
theorem layer2 : layer certificate 2=true := by decide +kernel
theorem layer3 : layer certificate 3=true := by decide +kernel
theorem layer4 : layer certificate 4=true := by decide +kernel
theorem layer5 : layer certificate 5=true := by decide +kernel
theorem layer6 : layer certificate 6=true := by decide +kernel
theorem layer7 : layer certificate 7=true := by decide +kernel
theorem layer8 : layer certificate 8=true := by decide +kernel
theorem layer9 : layer certificate 9=true := by decide +kernel
theorem layer10 : layer certificate 10=true := by decide +kernel
theorem layer11 : layer certificate 11=true := by decide +kernel
theorem layer12 : layer certificate 12=true := by decide +kernel
theorem layer13 : layer certificate 13=true := by decide +kernel
theorem layer14 : layer certificate 14=true := by decide +kernel
theorem layer15 : layer certificate 15=true := by decide +kernel
theorem layer16 : layer certificate 16=true := by decide +kernel
theorem layer17 : layer certificate 17=true := by decide +kernel
theorem layer18 : layer certificate 18=true := by decide +kernel
theorem layer19 : layer certificate 19=true := by decide +kernel
theorem layer20 : layer certificate 20=true := by decide +kernel
theorem layer21 : layer certificate 21=true := by decide +kernel
theorem layer22 : layer certificate 22=true := by decide +kernel
theorem layer23 : layer certificate 23=true := by decide +kernel
theorem layer24 : layer certificate 24=true := by decide +kernel
theorem layer25 : layer certificate 25=true := by decide +kernel
theorem layer26 : layer certificate 26=true := by decide +kernel
theorem layer27 : layer certificate 27=true := by decide +kernel
theorem layer28 : layer certificate 28=true := by decide +kernel
theorem layer29 : layer certificate 29=true := by decide +kernel
theorem checked_layers (n : Nat) (h : n≤29) : layer certificate n=true := by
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
  · exact layer29
end UniversalHeight.Thirteen
