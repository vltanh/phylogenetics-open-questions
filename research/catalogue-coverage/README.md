# Theoretical question coverage

The legacy snapshot `39cac106a9b086afcbea62176418540c046971be` supplies the 3,311 questions recorded as both theoretical and open in the grouped catalogue files. The current status column is derived by the catalogue index at [main revision `19475e5e4d`](https://github.com/vltanh/phylogenetics-open-questions/tree/19475e5e4d070a4d8b7c22d2fb896db2129dce50).

| Current status of legacy questions | Count |
| --- | ---: |
| Solved | 193 |
| Claimed | 82 |
| Partial | 269 |
| Open | 2,767 |

Of the open legacy questions, 2,057 have no stable-ID match in the available PR titles or branch names. The remaining 710 matches are search leads. The catalogue index supplies the status from the records and checks on main.

- [Legacy inventory](coverage.tsv) includes original source locations, current relationship IDs, and candidate PR matches.
- [Additional current open IDs](new-current-open.tsv) lists 172 theoretical questions outside the legacy cohort.
- [Research assignments and question PRs](assignments.tsv) records work in progress and submitted outcomes by stable question ID.

The all-state PR search reached PR 1837 as fetched at 2026-12-04T07:43:16Z. The assignment file also records any newer packages already confirmed by direct PR inspection.

## Landmark papers

[landmark-coverage.tsv](landmark-coverage.tsv) filters the legacy cohort by the `starred = true` Boolean in the nine Formal Phylogenetics hub paper catalogues. It uses the catalogue year and sorts recent sources first. The snapshot identifies 194 legacy theoretical questions in starred papers, of which 91 remain open on main. Candidate PRs record research leads until their active relationships reach main.
