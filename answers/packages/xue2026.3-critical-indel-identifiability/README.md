# Joint identifiability at equal insertion and deletion rates

For a fixed nonempty binary root word in the model without immigration, the critical length variance is \(2M\lambda t\). Paired leaf length covariances give the scaled rooted metric. With known refresh composition, centered counts recover the substitution attenuation, and first-symbol probabilities at known lengths give the ordered root word. At deterministic refresh, substitution is invisible precisely when every original symbol is the refresh symbol.

[Manuscript](docs/paper.pdf) · [Source and proof review](docs/RESEARCH.md) · [Standalone archive](SUBMISSION.md)

The Python reference solves the finite coefficient inverse with exact rational arithmetic. The checks use synthetic abstract symbols.

~~~sh
python3 -B checks/verify.py
sha256sum -c submission.zip.sha256
~~~

The [Lean project](lean/CriticalIndel/Verified.lean) verifies the finite critical moment, covariance, attenuation and polynomial statements.
