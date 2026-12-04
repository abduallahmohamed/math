# aiXiv submission package

The fields below are ready to paste into the submission form. Attach `../paper/main.pdf`. Optionally attach the LaTeX source `../paper/main.tex`.

## Title

Rational Rotations Have Prime Factors: A Machine-Checked Proof and an Exact Rotation Library

## Authors

1. Abduallah Mohamed. Website: https://abduallahmohamed.com. Corresponding author.
2. Claude (Anthropic). AI system: Claude Opus 5.5 and Claude Fable 5.2.
3. Gemini (Google). AI system.

## Abstract (plain text)

Every rotation of R^3 with rational matrix entries is a product of prime rotations (rotations induced by integer quaternions of prime norm) and at most one half-turn. For primitive products of odd primes taken in a fixed order, the factorization is unique up to unit migration, and a rotation determines its primitive quaternion up to sign. The underlying arithmetic of integer quaternions is classical, due to Lipschitz, Hurwitz and Pall.

We machine-check these statements, phrased for rotations, in Lean 4 with Mathlib. The development has no sorry and uses only the three standard axioms. It also proves that, for an odd prime p, exactly 4(p+1)p^(k-1) distinct rotations come from primitive quaternions of norm p^k, and it gives an explicit error bound for approximating real rotations by exact rational ones.

Separately, we provide a header-only C99 library and benchmark it. The library is tested, not verified. Composing rotations of the cube through a 24x24 table takes 0.52 ns: 4.7x faster than a double-precision quaternion product and 7.5x faster than a double-precision matrix product. Applying an exact integer rotation to a vector costs about 3x a double-precision matrix, in exchange for exact, bit-reproducible integer results within documented overflow bounds. For general rotations, the integer encoding is less compact than standard smallest-three quantization. All methods are O(1) per vector, so every gain is a constant factor.

## Keywords

rotations; quaternions; SO(3); integer quaternions; prime factorization; Lean 4; Mathlib; formal verification; exact arithmetic; computational geometry

## Subject areas (choose the closest options the form offers)

- Primary: Mathematics, number theory / formal verification
- Secondary: Computer science, computational geometry / graphics / robotics

## Code and data availability

- Repository: https://github.com/abduallahmohamed/math (folder `prime-rotations/`)
- Release: https://github.com/abduallahmohamed/math/releases/tag/v1.0
- Archived DOI (Zenodo): https://doi.org/10.5281/zenodo.24818839 (all versions); v1.0: https://doi.org/10.5281/zenodo.24818840

## License

The paper is CC BY 4.0. The code is Apache-2.0.

## Author contributions and AI disclosure

- **Abduallah Mohamed** conceived the project (primes as a basis for the arithmetic of rotations, aimed at better engineering rotation code), directed all stages, and takes responsibility for the content.
- **Gemini (Google)** contributed the initial exploratory construction. Review found it mathematically incorrect, and it was discarded.
- **Claude (Anthropic)** did the remaining work:
  - Claude Opus 5.5 reviewed the initial construction, designed the corrected framework, and wrote the Python reference and the paper draft.
  - Claude Fable 5.2 wrote the Lean 4 formalization.
  - A Claude agent wrote the C99 library, tests and benchmarks.

Every result attributed to Lean is machine-checked. The axioms can be listed with `lake env lean Axioms.lean`. Two independent AI reviewers (Claude Fable and Claude Opus) audited the paper against the Lean statements before release, and their findings were addressed.

## Checklist before submitting

- [ ] Create an aiXiv account and log in. Only you can do this.
- [ ] Attach `paper/main.pdf`.
- [ ] Review the form's terms and agree to them yourself.
