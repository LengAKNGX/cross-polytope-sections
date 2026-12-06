# Maximal Hyperplane Sections of the Cross-Polytope and Quadratic Stability

**Zhaoli Wang** (Southeast University) and **Lingbo Wang** (Nanjing Forestry University)

[Research draft v0.1 (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex)

The manuscript studies central hyperplane sections of the cross-polytope (the ℓ₁ unit ball) that contain the barycenter of a prescribed facet. It addresses the [Brazitikos–Pandis Conjecture 5.2](https://arxiv.org/abs/2606.07163), describes the maximizing directions, and gives a dimension-independent quadratic stability estimate for dimensions at least six. This version is a research draft for public review and has not undergone journal peer review.

The manuscript's **AI Declaration** describes how OpenAI GPT-6.2 Sol and GPT-6.1 Sol contributed to key arguments in both proofs, the exact symbolic checks, the Lean formalization, and the manuscript. A complete independent human verification of the proofs has yet to be documented.

## Review and feedback

Journal submission is currently on hold. We are sharing this draft and its verification materials so readers can independently check the proofs and computations, flag gaps, and build on any results they verify. We welcome feedback and aim to record corrections and verification results here.

Please use this repository's Issues tab to report a proof gap, a mismatch between the manuscript and Lean, or an exact computation that fails to reproduce. Include the draft version, theorem or equation number, and the step in question. Two places where we would particularly welcome scrutiny are the reduction to candidate maximizing directions and the dimension-independent bound in the stability theorem.

## Reproduce the checks

### Exact symbolic calculations

In a Python environment, install the pinned SymPy version and run the checks from the repository root:

```sh
python -m pip install -r symbolic/requirements.txt
python symbolic/verify_certificates.py
python symbolic/verify_polynomials.py
python symbolic/verify_supplement.py
```

The manuscript verifier uses only Python's standard library. The other two scripts independently reproduce the finite-dimensional maximum comparison (dimensions 4–10) and the finite-dimensional stability check (dimensions 6–10). Each script writes its coefficients beside itself. Compare those JSON files with the tracked copies using `git diff -- symbolic`.

### Lean formalization

With [Elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The Lean toolchain and mathlib revision are pinned. The geometric statements are in [SectionGeometricTheorems.lean](lean/SectionProof/SectionGeometricTheorems.lean): `geometric_section_maximum` and `geometric_maximum_attained` give the maximum for dimensions at least two, `geometric_equality_iff_orbit` gives the equality cases, and `normalized_geometric_uniform_stability` states the stability estimate for dimensions at least six. [Audit.lean](lean/Audit.lean) prints the axiom dependencies of the results.

**Verification status.** The Lean proof and audit sources in this repository match the sources used in the earlier axiom audit, which checked 513 declarations. A clean build from this GitHub checkout has yet to be verified.

## Citation

Zhaoli Wang and Lingbo Wang, *Maximal restricted sections of the cross-polytope and their stability*, research draft v0.1, 6 December 2026.

## Copyright

© 2026 Zhaoli Wang and Lingbo Wang. All rights reserved. Third-party dependencies and materials remain subject to their own terms.
