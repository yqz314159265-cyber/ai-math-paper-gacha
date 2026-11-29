# Formula-level comparison

The source wording for Conjecture 133 is

`path(G) ≥ rad(G) + [average of λ(v)] χ_C4`.

Its accompanying definition says `χ_C4` equals 1 for a C4-free graph and 0 otherwise. In the local formal theorem, `hasC4` is existence of four distinct vertices with the four cycle edges (extra chords are allowed), and `cC4 := if hasC4 then 0 else 1`. Thus the cycle indicator itself agrees with the source definition.

The formal right-hand side is `rad + l(G)^cC4`, where `l(G)` is the real average local independence number. This is not syntactically the source's “bracketed average times characteristic function.” For a C4-containing graph, the formal exponent contributes 1, matching the source's zero contribution. For a C4-free graph, the formal statement adds the real average, whereas a literal bracket-times-indicator reading adds the bracketed quantity.

Whether source square brackets mean floor is not established from the primary source checked for this report; the source page gives the bracketed formula but does not define that bracket notation. The floor comparison in `probe_wowii133.py` is therefore a labeled interpretation, not a source-verified equivalence. A third-party rendering of the formalization states that the authors read the brackets as floor, but that editorial explanation is not primary-source evidence.

Concrete divergence:

* In `K_{1,6}`, `l(G)=12/7` and `χ_C4=1`. The formal RHS is `1+12/7=19/7`; floor-times-indicator gives `1+⌊12/7⌋=2`.
* In `K_{2,4}`, `l(G)=8/3` and `χ_C4=0`. The formal RHS is `2+(8/3)^0=3`; bracket-times-indicator gives `2+0=2` under any interpretation of the bracket.

Accordingly, the local theorem proves a distinct numerical formulation from the printed expression unless further source documentation establishes an equivalent convention and the formal statement is adjusted accordingly. No conjecture proof or counterexample follows from the finite enumeration.
