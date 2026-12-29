# Generalized Star Height at Most One

Every regular language over a finite alphabet has a generalized regular expression of star height at most one, with complement taken over the same alphabet. The bound is optimal even for a one-letter alphabet. The construction yields a common finite dictionary for the two factors described in the paper, and the exact height is computable from a finite automaton.

This repository contains the Lean development for [Hexagon 2612.10435v2](https://hexagonmath.org/2612.10435v2). The 2,816 core project files, including 2,812 Lean files, were restored from the [published ancillary files](https://hexagonmath.org/src/2612.10435v2/anc). Their SHA-256 hashes agree with the published manifest at [verification/hexagon-v2.json](verification/hexagon-v2.json).

## Check the proof

Use [Lean 4.24.0](lean-toolchain) and Lake. The core project uses the Lean standard library.

~~~sh
python3 verification/check-source.py
lake build GSH GSH.PositiveForm.Occurrences GSH.Synthesis.Minimum
lake env lean -t0 -DwarningAsError=true MainCheck.lean
lake env lean -t0 -DwarningAsError=true BinaryCheck.lean
lake env lean -t0 -DwarningAsError=true --run SynthesisExamples.lean
~~~

The upper bound and optimality appear in [GSH/Solution.lean](GSH/Solution.lean). [GSH/PositiveForm/Bits.lean](GSH/PositiveForm/Bits.lean) gives the two languages with a common dictionary. [GSH/Synthesis/Minimum.lean](GSH/Synthesis/Minimum.lean) constructs a height-minimizing expression.

Section 1.10 of the paper describes the additional verification. The [Mathlib comparison](verification/comparison/Solution.lean) states the upper bound and sharpness in the language of OpenAI's generalized regular expressions and Mathlib's regular languages. The [Nanoda verification log](verification/nanoda-full-import.log) records an independent check of 18 statements and 44,047 declarations using OpenAI's original definition file. The original ancillary archive documents how to reproduce these optional checks.

## Contributions and license

Ryuya Hora chose the problem, directed the project and reviewed the significance and importance of the main theorem. OpenAI Codex and GPT-6.2 Sol produced and checked the formal development. The manuscript and proof code are primarily AI-generated. Section 1.10 of the paper describes the scope of the checks and the contribution statement describes the roles in more detail.

The project is distributed under [CC BY 4.0](LICENSE). The optional comparison uses the [OpenAI definition file](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Computability/StarHeight/Model.lean) as a separate Apache-2.0 input. A citation for the paper is in [verification/2612.10435v2.bib](verification/2612.10435v2.bib).
