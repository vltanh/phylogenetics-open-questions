module

public import NearStack.WitnessGraph

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Witness

set_option maxHeartbeats 1600000

lemma clusterFive12 :
    Cluster witnessFive {1,2,-2,-4,-7} := by
  refine cluster_cert witnessFive rankFive orderFive
    {(-3,-4),(-7,-8)} (-2) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterFive24 :
    Cluster witnessFive {2,4,-7,-8} := by
  refine cluster_cert witnessFive rankFive orderFive
    {(-3,-4),(-6,-8)} (-7) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterFive0234 :
    Cluster witnessFive {0,2,3,4,-3,-4,-5,-6,-7,-8} := by
  refine cluster_cert witnessFive rankFive orderFive
    {(-2,-4),(-7,-8)} (-3) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven034 :
    Cluster witnessSeven {0,3,4,-3,-4,-6,-7,-11} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-7,-9),(-11,-12)} (-3) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven035 :
    Cluster witnessSeven {0,3,5,-3,-4,-7,-9,-10} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-4,-6),(-8,-9),(-10,-12)} (-3) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven124 :
    Cluster witnessSeven {1,2,4,-2,-5,-6,-11} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-4,-6),(-8,-9),(-11,-12)} (-2) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven125 :
    Cluster witnessSeven {1,2,5,-2,-5,-8,-9,-10} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-7,-9),(-10,-12)} (-8) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven03456 :
    Cluster witnessSeven {0,3,4,5,6,-3,-4,-6,-7,-9,-10,-11,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-8,-9),(-11,-12)} (-3) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven12456 :
    Cluster witnessSeven {1,2,4,5,6,-2,-5,-6,-8,-9,-10,-11,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-4,-6),(-7,-9),(-11,-12)} (-8) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven05 :
    Cluster witnessSeven {0,5,-7,-9,-10} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-8,-9),(-10,-12)} (-7) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven24 :
    Cluster witnessSeven {2,4,-5,-6,-11} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-4,-6),(-8,-9),(-11,-12)} (-5) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven34 :
    Cluster witnessSeven {3,4,-4,-6,-11} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-8,-9),(-11,-12)} (-4) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven56 :
    Cluster witnessSeven {5,6,-10,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-8,-9),(-11,-12)} (-10) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

lemma clusterSeven46 :
    Cluster witnessSeven {4,6,-11,-12} := by
  refine cluster_cert witnessSeven rankSeven orderSeven
    {(-5,-6),(-8,-9),(-10,-12)} (-11) _ ?_ ?_ ?_ ?_
  · unfold Network.Switching
    decide +kernel
  all_goals decide +kernel

end Witness
end NearStackProof
