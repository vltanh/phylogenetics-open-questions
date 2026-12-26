# Standalone source package

The [manifest](manifest.json) pins the source package and every archived
file by SHA-256. [source.zip](source.zip) contains the manuscript, Lean
project and exact checker. Verify the extracted files with
`sha256sum -c source-files.sha256` using the accompanying
[source manifest](source-files.sha256). The scope and executed checks are
in [verification.json](verification.json).

Use project path `lean`, metadata `lean/formalization.yaml`, and Comparator
configuration `lean/palomar/QuartetReplication/comparator.json`.
