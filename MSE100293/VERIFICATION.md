# Verification and replay

## Scope

The Lean sources establish the case of one nonzero translation period, the existence of arbitrarily large connected fundamental patches in that case, refinement, and equivalence with the remaining aperiodic assertion. They do not prove that every plane-tiling polyomino has a periodic tiling. The simultaneous exact-cover argument in [Annihilators.md](proof/Annihilators.md) is a separate, independently reviewed proof in prose, outside the Lean audit.

## Fixed inputs

- [Corrected statement](https://github.com/lefttosolve2/open-math-agents/blob/a3dd926d60804c1b3d2a1ff02c5c17ff121277ac/statements/mse-100293-c2.lean) at Git blob `b23e6c152b78ddab5796bcba8b6c52dd0d525036`, SHA-256 `e1cf6e065fd0dc2a31d271c18e37b4e2947a670d684e326b49e19f886c38e75f`.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) pin from the upstream catalogue. Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) at `0df444a360eaa60ab8c11dca51a86af692955474`. The script checks the umbrella module, Lake configuration, dependency manifest and eight package revision entries. The local library was a prebuilt distribution. These checks are not a byte audit of every installed object.

## Reproduction

Use Python 3.13 and the prebuilt Lean and Mathlib versions above. Place the Lean distribution in `TOOLCHAIN/lean` and the compiled Mathlib checkout in `TOOLCHAIN/m`, using the standard Lake build and dependency paths. Supply a separate copy of the upstream statement with its original LF line endings. From the extracted package directory run the following commands with actual paths substituted. Choose fresh local folders for the two runs.

```text
python -I -B -X utf8 verification/verify.py --statement STATEMENT --toolchain TOOLCHAIN --out build/first
python -I -B -X utf8 verification/verify.py --statement STATEMENT --toolchain TOOLCHAIN --out build/second
```

[verify.py](verification/verify.py) copies the two sources into each new run directory, isolates library and temporary paths, compiles the files in order and generates an audit module. It compares the original definitions and proposition to the pin, checks the target by definitional equality and checks the conditional statement and equivalence at their stated types. It never imports the source placeholder. Lean options are `-j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. Each subprocess has a 240-second timeout.

On 29 December 2026 UTC both clean runs passed, with matching axiom logs. All 89 named declarations were checked using `#print axioms`. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. This is local verification of the stated results. No full-root checker result or official acceptance is claimed.
