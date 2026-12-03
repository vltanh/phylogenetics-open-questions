# Standalone Palomar source

Extract palomar-submission.tar.gz, then use lean/palomar/HoldoutCertificate
for the independent Challenge, matching Solution, Comparator input and
formalization metadata. The Lean root pins the toolchain and Mathlib.

Six proof placeholders remain in each theorem copy. Lean and Comparator
were intentionally left uncompiled. Verify the archive in this directory with
sha256sum -c SHA256SUMS.
