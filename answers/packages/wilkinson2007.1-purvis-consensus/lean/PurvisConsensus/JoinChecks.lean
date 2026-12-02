import PurvisConsensus.JoinChecks00
import PurvisConsensus.JoinChecks01
import PurvisConsensus.JoinChecks02
import PurvisConsensus.JoinChecks03
import PurvisConsensus.JoinChecks04
import PurvisConsensus.JoinChecks05
import PurvisConsensus.JoinChecks06
import PurvisConsensus.JoinChecks07
import PurvisConsensus.JoinChecks08
import PurvisConsensus.JoinChecks09
import PurvisConsensus.JoinChecks10
import PurvisConsensus.JoinChecks11
import PurvisConsensus.JoinChecks12
import PurvisConsensus.JoinChecks13
import PurvisConsensus.JoinChecks14
import PurvisConsensus.JoinChecks15

-- Generated verification declarations. The kernel checks each certificate block.
namespace PurvisConsensus
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def joinRows : List JoinRow :=
  joinRows00 ++
  joinRows01 ++
  joinRows02 ++
  joinRows03 ++
  joinRows04 ++
  joinRows05 ++
  joinRows06 ++
  joinRows07 ++
  joinRows08 ++
  joinRows09 ++
  joinRows10 ++
  joinRows11 ++
  joinRows12 ++
  joinRows13 ++
  joinRows14 ++
  joinRows15 ++
  joinRows16 ++
  joinRows17 ++
  joinRows18 ++
  joinRows19 ++
  joinRows20 ++
  joinRows21 ++
  joinRows22 ++
  joinRows23 ++
  joinRows24 ++
  joinRows25 ++
  joinRows26 ++
  joinRows27 ++
  joinRows28 ++
  joinRows29 ++
  joinRows30 ++
  joinRows31 ++
  joinRows32 ++
  joinRows33 ++
  joinRows34 ++
  joinRows35 ++
  joinRows36 ++
  joinRows37 ++
  joinRows38 ++
  joinRows39 ++
  joinRows40 ++
  joinRows41 ++
  joinRows42 ++
  joinRows43 ++
  joinRows44 ++
  joinRows45 ++
  joinRows46 ++
  joinRows47 ++
  joinRows48 ++
  joinRows49 ++
  joinRows50 ++
  joinRows51 ++
  joinRows52 ++
  joinRows53 ++
  joinRows54 ++
  joinRows55 ++
  joinRows56 ++
  joinRows57 ++
  joinRows58 ++
  joinRows59 ++
  joinRows60 ++
  joinRows61 ++
  joinRows62 ++
  joinRows63

theorem joinRows_cover : joinRows.map Prod.fst = disjointPairs := by
  decide +kernel

theorem joinRows_verified : joinRows.all checkJoinRow = true := by
  simp only [joinRows, List.all_append, Bool.and_self,
    joinRowsChecked00, joinRowsChecked01, joinRowsChecked02, joinRowsChecked03,
    joinRowsChecked04, joinRowsChecked05, joinRowsChecked06, joinRowsChecked07,
    joinRowsChecked08, joinRowsChecked09, joinRowsChecked10, joinRowsChecked11,
    joinRowsChecked12, joinRowsChecked13, joinRowsChecked14, joinRowsChecked15,
    joinRowsChecked16, joinRowsChecked17, joinRowsChecked18, joinRowsChecked19,
    joinRowsChecked20, joinRowsChecked21, joinRowsChecked22, joinRowsChecked23,
    joinRowsChecked24, joinRowsChecked25, joinRowsChecked26, joinRowsChecked27,
    joinRowsChecked28, joinRowsChecked29, joinRowsChecked30, joinRowsChecked31,
    joinRowsChecked32, joinRowsChecked33, joinRowsChecked34, joinRowsChecked35,
    joinRowsChecked36, joinRowsChecked37, joinRowsChecked38, joinRowsChecked39,
    joinRowsChecked40, joinRowsChecked41, joinRowsChecked42, joinRowsChecked43,
    joinRowsChecked44, joinRowsChecked45, joinRowsChecked46, joinRowsChecked47,
    joinRowsChecked48, joinRowsChecked49, joinRowsChecked50, joinRowsChecked51,
    joinRowsChecked52, joinRowsChecked53, joinRowsChecked54, joinRowsChecked55,
    joinRowsChecked56, joinRowsChecked57, joinRowsChecked58, joinRowsChecked59,
    joinRowsChecked60, joinRowsChecked61, joinRowsChecked62, joinRowsChecked63]

end PurvisConsensus
