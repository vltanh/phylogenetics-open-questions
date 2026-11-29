# Parked quartet attempt: prior publication found

Initial target: `wilkinson2007.4` and `.7`.

An exact search independently found six equal input occurrences on seven
taxa with a unique quartet-fit optimum of 117 and runner-up 116. Rooting at
external taxon 6, the five distinct remaining rooted topologies were:

```text
(((0,5),(2,(3,4))),1)           multiplicity 1
(((0,4),(2,(3,5))),1)           multiplicity 1
((0,(2,(3,(4,5)))),1)           multiplicity 1
(((((0,5),4),1),3),2)          multiplicity 2
(((0,1),2),((3,4),5))          multiplicity 1
```

The unique optimum, again rooted at taxon 6, is
`(((((0,5),4),3),2),1)`. Every input displays `01|23`; the optimum displays
`03|12`. Exhaustive integer scoring checked all 945 unrooted binary trees
on seven taxa.

This was **not a new resolution**: Lafond and Scornavacca (CPM 2017),
Theorem 14 and Appendix B.2, already give a unique optimum violating a
unanimous quartet. The quartet route was therefore stopped. The witness is
recorded only as a computational checkpoint; it has no Lean or Palomar
claim in this package. No minimum-size claim is made. Work pivoted to the
remaining starred rooted-triplet question .6.
