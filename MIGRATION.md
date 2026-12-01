# Migration and compatibility

The canonical registry is per-question JSON with nested answer records. No top-level answers directory is needed. The legacy checkout at https://github.com/vltanh/phylogenetics-open-questions/tree/91309e9b35fd394be8c7cc32707f13e91699ea13 is the migration source.

The initial import preserves question IDs, text, status, provenance, related works, package associations and actual historical checks. Imported answer records point to the same repository at the **immutable legacy commit**, preserving reproducibility without duplicating large proof trees or changing registered Palomar paths. A legacy label is not proof of current verification; raw historical evidence is retained and unclassified coverage is used where the index makes no specific primary-question claim. Original literature authors and responsible registered claimants are distinct. Published works in a legacy question's bibliography are not automatically promoted to complete answers.

Existing `drafts/`, `research/`, TSV indexes, and their CI/scripts remain available until a separate checked payload and consumer migration. Do not add new contributions to those structures. When migrating a payload to local questions/<id>/answers/<id>, retain old immutable links; update every relative dependency, README, CI and external catalogue reference, test representative builds and preserve unique files/variants and PR provenance. Once consumers use JSON and all old artifacts are demonstrably accessible, remove the obsolete root directories/tables and retire batch scripts. Do not delete historical records or alter immutable registered Palomar versions.

`tools/registry.py` validates the JSON registry and generates a JSON index. The one-way legacy import helper is for migration only. It never deletes sources. Keep the source commit explicit and run on a clean checkout. If old TSV changes arrive during transition, review and reconcile them rather than overwriting independent new questions or answers.

Apache-2.0 remains the repository license; preserve externally licensed works' own terms.
