# Generalized Star Height at Most One

Every regular language over a finite alphabet has a generalized regular expression of star height at most one. A one-letter alphabet already attains the bound. This is the upper bound and optimality in Theorem 1.1 of [Hexagon 2612.10435v2](https://hexagonmath.org/2612.10435v2).

[Challenge.lean](Challenge.lean) defines the expressions and states the two results using Mathlib's notion of a regular language. [Solution.lean](Solution.lean) proves them through a [bridge](GSH/Registry/Bridge.lean) that connects the expression semantics and automata to the paper's Lean implementation. [GSH/Solution.lean](GSH/Solution.lean) contains the underlying proofs. The exact Lean 4.24.0 source, including the executable examples and certificates, is in the [Hexagon v2 ancillary archive](https://hexagonmath.org/src/2612.10435v2/anc) and the Git tag `hexagon-2612.10435v2`.

Use Lean 4.37.0 and Lake. The toolchain and all external dependencies are pinned.

~~~sh
lake exe cache get Mathlib/Computability/DFA.lean
lake build GSH Solution
~~~

The two deliberate proof holes in `Challenge.lean` describe what Comparator asks the solution to prove. The [Palomar preflight](.github/workflows/palomar.yml) checks the statement types, their definitions, the allowed axioms, and the exported proof terms.

Ryuya Hora chose the problem, directed the project, and reviewed the significance and importance of the main theorem. The manuscript and proof code are primarily AI-generated through OpenAI Codex and GPT-6.2 Sol. [formalization.yaml](formalization.yaml) gives the scope and provenance. This work was supported by JSPS KAKENHI Grant Number JP26K24500.

[CC BY 4.0](LICENSE) covers the original development. [Third-party notices](THIRD_PARTY.md) identify the Apache-2.0 model reused from OpenAI.
