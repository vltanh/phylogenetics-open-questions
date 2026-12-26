# Source and verification scope

Moulton and Wu, Section 6, ask how temporal compatibility interacts with upward planarity. Theorem 4.1 describes ordinary planarity properties at low levels. Bachmaier, Brandenburg and Forster give recognition and embedding with supplied row assignments. The structural question is which network classes admit drawings for every compatible clock.

The level-one construction traverses the tree of forks and gall blocks, placing the subdrawings in disjoint leaf intervals. A spine segment that enters a later attachment interval lies below that attachment's root time. Both parent segments entering a hybrid are horizontal. The argument applies to all compatible times with the same columns.

In the level-two example, the two pairs of branches below the forks stay contiguous until a hybrid event. Only the two inner branches can form the first horizontal connection. Any of its three leaf paths still present at the second event lies between the remaining branches and prevents that event's horizontal connection. If all three paths have terminated, the staggered columns in the manuscript give a straight-line drawing. A simultaneous hybrid event would require two independent horizontal connections across the same unique boundary between the branch pairs.

The exact segment checks cover systematic gall shapes. Independent track-order enumeration checks simultaneous events and whether each of the first event's leaves ends before, at, or after the second event. The finite clock search by compatible equality-class orders does not give a bound that avoids enumerating those orders.

The [archived Lean project](https://github.com/vltanh/phylogenetics-open-questions/tree/9c539ea495ae8635e3567373245ec3cae4db5498/drafts/moulton2023.7-temporal-levels/lean) has unproved geometry and combinatorics targets. Its pinned build reports an incompatible `SimpleGraph` instance construction and missing size binders in the Challenge. The manuscript and executable checks supply the draft evidence.
