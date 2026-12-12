# Normalized restriction for bounded orthonormal systems

**AI-assisted research draft · Awaiting peer review · 12 December 2026**

The argument, Lean code and accompanying guide were developed with substantial assistance from ChatGPT under human direction. The statements have passed Lean and independent kernel checks. Their correspondence with the original mathematical problem, the proof's significance and its novelty remain open to expert assessment. This repository makes no claim of priority or endorsement by the authors of the conjecture.

This repository presents a proposed proof of [Conjecture 4.2 of Demeter, Jung and Ryou](https://arxiv.org/pdf/2411.04248v1#page=15) for bounded orthonormal systems. It also treats the endpoint **q = p > 2** and proves a quantitative upper-tail estimate for sampling without replacement. The selection constant depends only on the target exponent and the uniform bound on the system.

[Three-page guide](DJR-Guide.pdf) · [Lean statement in Mathlib norms](Lean/Direct.lean) · [Single-file proof](DJRStandalone.lean) · [Verification transcript](Verification/Full.txt)

## Where to start

[DJR-Guide.pdf](DJR-Guide.pdf) gives the exact statements, a proof outline and a map to the code. For an independent comparison with [Demeter, Jung and Ryou, Conjecture 4.2, p. 15](https://arxiv.org/pdf/2411.04248v1#page=15), read the statement of [DJR.normalized_selection](Lean/Direct.lean) first. Its type uses Mathlib definitions throughout. It binds a uniform constant before choosing the exponent q, the probability space and the population. All coefficients are complex and use counting measure. The subfamily has its own coefficient space, size and normalization.

[DJRStandalone.lean](DJRStandalone.lean) is the complete single-file edition with Mathlib imports. The modular edition contains the same proofs and a final inspection module. Use either edition in a given Lean session. The [single-file transcript](Verification/Standalone.txt) shows the elaborated types and axiom reports for all ten entry points without requiring a local installation.

| Declaration in namespace DJR | Start in single file | Purpose |
|---|---:|---|
| normalized_selection | 4302 | Mathlib norms, least population constant and selected family |
| conjecture_4_2 | 4185 | Strict range 2 ≤ q < p |
| selection_endpoint | 4165 | Uniform for 2 ≤ q ≤ p with p > 2 |
| concentration | 4148 | Upper tail (A) for the actual least constants |
| typical_selection | 4627 | Exceptional fraction for every positive size through the rounded selection size |
| kStar_norm_characterization | 4276 | Identification of the infimum with the least admissible norm constant |
| upper_uniform | 3713 | Upper tail for any valid population bound |
| original_theorem_one | 4369 | Power-separated density estimate in the earlier seven-page draft |
| original_corollary | 4564 | Earlier strict case with explicit threshold for m |
| original_endpoint_corollary | 4588 | Earlier log m estimate under a growth hypothesis |

## Proof dependencies

- [Integral definitions](Lean/DJRProblem.lean), [integrability](Lean/DJRInterpolationBase.lean), [least constants](Lean/DJRInterpolationActual.lean) and [norm comparison](Lean/DJRInterpolationNorm.lean) relate the powered inequalities to ordinary norms. Nonempty families are indexed by Fin m with m ≥ 1. The sampling law counts n-element sets without replacement.
- [Complex duality](Lean/DJRDual.lean) and [truncation](Lean/DJRDualTruncate.lean) supply the two classes. [Small sets](Lean/DJRDualSmall.lean) bounds the mass on each subset via the finite-system estimate starting at exponent 2. This suffices for the large-coordinate step.
- [Analytic cover](Lean/AnalyticCover.lean) instantiates the [greedy argument](Lean/EntropyBound.lean) using an even power above the conjugate exponent. The [polynomial estimate](Lean/AnalyticCoverTaylor.lean), [energy bounds](Lean/AnalyticCoverEnergy.lean) and [signed increments](Lean/AnalyticCoverStep.lean) discharge the analytic assumptions. The greedy approach draws on [Burstein, Iosevich and Krause](https://arxiv.org/abs/2609.12566).
- [Sampling](Lean/Sampling.lean), [exponential bounds](Lean/SampleTail.lean), [transfer from finite nets](Lean/SampleTailNet.lean), [tail estimates](Lean/TailApply.lean), [grid estimates](Lean/GridApply.lean) and [the union over levels](Lean/GridJoin.lean) control both classes on the same set of samples.
- [Summation](Lean/WeightedBandsDual.lean) retains the leading coefficient. [Upper.lean](Lean/Upper.lean) proves the uniform bound. [Selection.lean](Lean/Selection.lean) applies the interpolation and rounding lemmas, and [Typical.lean](Lean/Typical.lean) records the random selection conclusion for all allowed q. The final results have no assumed covering, interpolation, concentration or selection theorem.

The scope is the upper-tail theorem (A) from the research draft *Random restriction at every sampling density*, its selection consequences and the main probability estimates of the previous draft. The lower tail (A′), sharpness examples, mixed-norm extensions, simultaneous ordering and quartic application are outside this package.

## Reproduce the checks

Use Python 3.9 or later, Lake and the following dependency versions.

- Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

From the extracted directory, if an existing Lake project has the indicated Mathlib checkout and compiled dependencies, pass that project's directory as the positional argument. No other source files from the existing project are required.

```sh
python3 verify.py /path/to/prepared/project --mode standalone
python3 verify.py /path/to/prepared/project --mode lean
python3 verify.py /path/to/prepared/project --mode all
```

For a fresh installation with elan, the package supplies the toolchain, Lake file and pinned manifest. The setup step needs access to the dependency repositories and Mathlib cache unless already populated. With the package as the working directory, run

```sh
lake exe cache get
python3 verify.py --mode standalone
python3 verify.py --mode lean
```

To invoke Lean on the single file directly in the prepared environment, run

```sh
lake env lean -j2 --tstack=131072 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true DJRStandalone.lean
```

Each run of `verify.py` uses a new temporary output directory. The default mode `lean` builds the 47 modules including [Audit.lean](Lean/Audit.lean). Add `--jobs 1` for sequential compilation. The `standalone` mode checks the single file. Running `python3 assemble.py` regenerates that file and the Lake configuration from the modular sources. The standalone file does not import any local proof modules.

The optional `all` mode repeats the modular build, exports the ten named results with their dependencies and replays the same export twice. It requires compatible executables `leanexport`, `leanchecker` with `--from-export` support, and `nanoda_bin` in the Lake environment's PATH. No binaries or compiled dependency cache are included. The [Nanoda configuration](Audit.json) rejects any unpermitted axiom. The pretty-printer shows two representative statements. All ten entry points are in the export.

## Verification record

The [modular transcript](Verification/Full.txt) records the pinned checkout, strict build and successful replays with the Lean kernel and Nanoda. Nanoda checked 31,262 declarations, including dependencies. The single-file source has 200 theorem declarations, four of them private. Each of the ten entry points reports only `propext`, `Classical.choice` and `Quot.sound`. The SHA256SUMS file covers the formalization, guide, scripts and verification records. Run `shasum -a 256 -c SHA256SUMS` from this directory on macOS or `sha256sum -c SHA256SUMS` on Linux.

The [TeX source](DJR-Guide.tex) was compiled to the enclosed PDF.
