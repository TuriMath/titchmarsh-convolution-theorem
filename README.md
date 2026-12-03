# Titchmarsh convolution theorem

**Statement.** If `φ` and `ψ` are integrable on `(0, κ)` and their convolution `∫₀ˣ φ(t) ψ(x−t) dt` vanishes almost everywhere on `(0, κ)`, then there are `λ, μ ≥ 0` with `λ + μ ≥ κ`, `φ = 0` a.e. on `(0, λ)` and `ψ = 0` a.e. on `(0, μ)`.

**Source.** E. C. Titchmarsh, *Proc. London Math. Soc.* (2) 25 (1926) 283–302; see also Wikipedia, "Titchmarsh convolution theorem". It is a Tier 3 item (not in Freek's 100). We searched for a prior Lean formalization before starting and found none, so "first in Lean" is the claim, not "first ever".

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/TitchmarshConvolution/A.lean`](Theorems/TitchmarshConvolution/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/TitchmarshConvolution/B.lean`](Theorems/TitchmarshConvolution/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/TitchmarshConvolution/Equiv.lean`](Theorems/TitchmarshConvolution/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/TitchmarshConvolution/Proof.lean`](Theorems/TitchmarshConvolution/Proof.lean) | The proof of the theorem (applies `Lemmas.exists_core`) |
| [`Theorems/TitchmarshConvolution/Lemmas/`](Theorems/TitchmarshConvolution/Lemmas) | About 2300 lines of supporting lemmas |
| [`data/tasks/TitchmarshConvolution.json`](data/tasks/TitchmarshConvolution.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

The proof uses truncated Laplace transforms `F(z) = ∫₀^κ φ(t) e^{-zt} dt`: they are entire, of exponential type, and the convolution hypothesis gives a product estimate for `F·G`. The core step (`λ + μ ≥ κ`) follows Ransford's route: a Poisson–Jensen identity, the least harmonic majorant of `log ‖H‖` on the disc, the Herglotz representation, and a boundedness argument on a half-plane, with Liouville's theorem and Fourier uniqueness turning decay into vanishing of `φ` or `ψ` on a larger interval. `λ` and `μ` are the suprema of the vanishing intervals. The original plan (Jensen's formula, and a continuity reduction that turned out to be false for L¹) was replaced along the way; see issues #3, #5 and #10.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
