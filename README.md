# One bit for partially entangled qubit pairs

[Paper](output/pdf/N18.pdf) · [LaTeX](N18.tex) · [Proof guide](PROOF.md) · [Main theorem](N18/Coupled/Result.lean#L33) · [Verification log](output/verification.txt) · [Submission #163](https://github.com/jpbruneton/open_quantum_problems/issues/163)

**Partial progress on [Open Quantum Problems N18](https://openquantumproblems.com/p/N18).** For every **3/5 ≤ p < 1**, shared randomness and at most one bit from Alice to Bob per trial suffice to reproduce exactly the joint outcomes of all local finite-outcome projective measurements on

$$
|\psi_p\rangle=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle.
$$

The new sufficient endpoint is **3/5 = 0.6**, inclusive. This extends the [previous 5/8 result](https://github.com/Kuprel/oqm-n18/tree/95a763aa60366f75311c5b05ef7f6c359ea5cdf5). Protocol 5 of [Renner and Quintino, Quantum 7, 1149 (2023)](https://quantum-journal.org/papers/q-2023-10-24-1149/) has a cutoff near 0.83426. The [known case at 1/2](https://doi.org/10.1103/PhysRevLett.91.187904) is [proved separately](N18/Maximal.lean#L114). This theorem leaves **1/2 < p < 3/5** [undecided](N18/Coupled/Result.lean#L37). It gives a sufficient endpoint. Optimality is open.

For each fixed state, [one protocol and one probability law](N18/Projective.lean#L32) work simultaneously for every pair of settings. The functions are measurable in the shared seed for each fixed input. The compactness proof gives existence. It supplies neither a sampler for the global law nor a joint measurability guarantee in seeds and settings.

## How the bound is assembled

Write $c=2p-1$. In the finite-setting proof, Alice chooses between two random tables of Bob's replies. The key estimate bounds the probability that both tables lie in any given set. At the lowest biases, the [new joint law](PROOF.md#coupling-the-offers) allows the second table to depend on the first. The proof controls that dependence with a second variable in the cut inequality.

| State parameter $p$ | Bias $c$ | Proof |
| --- | --- | --- |
| $[3/5,5/8]$ | $[0.20,0.25]$ | [Coupled offers](N18/Coupled/Laws.lean), a [two-variable cut](N18/Coupled/Cut.lean#L48) and [five certificates](N18/Coupled/Result.lean#L16) |
| $[5/8,13/20]$ | $[0.25,0.30]$ | [Modified sampling laws](N18/Extension/Laws.lean), a [convexity correction](N18/Extension/Compensated.lean) and [four certificates](N18/Extension/Data.lean) |
| $[13/20,3/4]$ | $[0.30,0.50]$ | [Seven earlier certificates](N18/CertifiedRange.lean#L15) |
| $[3/4,1)$ | $[0.50,1)$ | [Analytic overlap estimate](N18/AnalyticRange.lean#L69) |

[`N18.three_fifths`](N18/Coupled/Result.lean#L16) combines the four arguments for spin measurements. [`N18.three_fifths_projective`](N18/Coupled/Result.lean#L33) then covers all finite-outcome projective settings.

## Reproduce the checks

With Python 3.9 or newer, the following command uses only the standard library. It compares the main statements, source links, two worked examples and certificate tables in the manuscript with Lean. It then calls the arithmetic checkers for the [seven original intervals](check_intervals.py), [four modified intervals](check_extension.py) and [five coupled intervals](check_coupled.py).

```sh
python3 -B check_paper.py
```

Expect 105 Lean references, 16 intervals, 228 positive knots and 15,586 endpoint rows. The continuous estimates and the passage from finite scores to all settings are proved in Lean.

With Elan installed, run the following commands from the repository root. Lean and Mathlib are pinned to v4.33.0.

```sh
lake exe cache get
./verify.sh
```

To import the theorem in Lean, use `import N18` followed by `#check N18.three_fifths_projective`.

The [script](verify.sh) builds the library, [audits axiom dependencies](Audit.lean), replays all 182 modules in the Lean kernel and runs [finite score tests](n18.py). The audit covers 6,171 declarations, including 4,818 theorems. It allows only `propext`, `Classical.choice` and `Quot.sound`. The integer certificates take time to check, particularly the lower bias intervals. [The log](output/verification.txt) records the results.

To compare the checked-in PDF with a fresh build, install Tectonic and uv and run `uv run render.py --check`. This checks the typeset text, page sizes, drawing commands and links to Lean. The PDF links use the [fixed proof revision](https://github.com/Kuprel/oqm-n18/tree/2fb419acbff910cfe0b1a4fc44a32350915b42e6). The revised paper and its build scripts were committed after that revision.

## Credits

Brett Kuprel directed the work. The [qubit measurement reduction](N18/Quantum.lean#L12) adapts the earlier files `Qubit.lean`, `Measurement.lean` and `WernerProjectors.lean`. All required proofs are included here.

OpenAI Codex was the only AI tool used. It searched the literature, developed the arguments and certificates, wrote the Lean proofs, verification scripts and manuscript, and ran the checks. Independent review is pending.
