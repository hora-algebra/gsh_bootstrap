# Third-party code

`Challenge.lean` and `GSH/Registry/Model.lean` contain the generalized regular expression model from [OpenAI's math repository at commit 231fff3](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Computability/StarHeight/Model.lean). The upstream file has SHA-256 `e3c7a7d3e2d198a9424726bcc0ffde005524de41654eac4ece0244e028a69bf0`.

The port adds a module header, narrows the Mathlib import to `Mathlib.Computability.DFA`, and exposes the definitions for comparison. The original model remains subject to the [Apache License, Version 2.0](verification/licenses/OpenAI-Apache-2.0.txt). The repository root license covers the original project material.
