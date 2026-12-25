# Fresh finite replay — 25 December 2026

All four Python check entry points passed using the exact supplied source files (executed from memory with Python 3 and `-B`, with the local `check_gates` import supplied from the same source). These checks are finite arithmetic evidence only.

```text
== check_gates.py
Dyadic scaling and unit residues passed, 37808 product cases
== check_payload.py
CRT roots: 41978 payloads: 806 empty systems: 135
== check_trace.py
Trace readout passed 34760 tests
== check_symmetric.py
Place and permutation checks 912
Exterior component inequalities 4017

```
