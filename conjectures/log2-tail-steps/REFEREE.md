# ACCEPT — count [A247983](https://oeis.org/A247983) and [A083706](https://oeis.org/A083706) once

Kimberling explicitly asks the equality iff membership question on A083706 (September 28, 2014). This resolves the missing predicate on A247983. Its offset is 1 and its program searches positive k. The sInf, inclusive sum and strict threshold match. a_spec supplies the minimum. kimberling_A247983 allows j = 0 as required by A083706's offset.

Both rational drops check by subtraction. The log series at 1/2 gives the zero limits. Integrality bridges the two strict bounds, and minimality forces the upper endpoint on a repeat. The separate k = 1 case gives n = 1. No numerical assumptions. Finch p. 15 was unavailable.

## Scope

The Lean file matches the Conj copy byte for byte. No sorry, native_decide, axiom declaration, unsafe or implemented_by found. Builds reserved for the orchestrator. Web and Zenodo ID searches and local GitHub greps of markprizmic1-source/oeis-conjecture-proofs (9ce7229), joaquinkeonimenendez-ops/oeis-conjecture-proofs (fffebe4) and the-omega-institute/trureturing (9127fc3fb) found no prior proof of the accepted claim(s). This spot-check cannot establish priority.
