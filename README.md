# One bit for partially entangled qubit pairs

[Paper](output/pdf/N18.pdf) · [LaTeX](N18.tex) · [Proof guide](PROOF.md) · [Main theorem](N18/CertifiedRange.lean#L28) · [Verification log](output/verification.txt)

**Partial progress on [Open Quantum Problems N18](https://openquantumproblems.com/p/N18).** For every **13/20 ≤ p < 1**, shared randomness and at most one bit from Alice to Bob per trial suffice to reproduce exactly the joint outcomes of all local finite-outcome projective measurements on

$$
|\psi_p\rangle=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle.
$$

The sufficient condition in [Renner and Quintino, Quantum 7, 1149 (2023)](https://quantum-journal.org/papers/q-2023-10-24-1149/) has a cutoff near 0.83426. The new sufficient endpoint is **0.65**, inclusive. The [known case at 1/2](https://doi.org/10.1103/PhysRevLett.91.187904) is [proved separately](N18/Maximal.lean#L114). The [remaining interval](N18/CertifiedRange.lean#L33) is **1/2 < p < 13/20**. Optimality is open.

For each fixed state, [one protocol and one probability law](N18/Projective.lean#L32) work simultaneously for every pair of settings. The functions are measurable in the shared seed for each fixed input. The compactness proof gives existence. It supplies neither a sampler for the global law nor a joint measurability guarantee in seeds and settings.

## How the bound is assembled

Write $c=2p-1$. The [seven interval certificates](PROOF.md#interval-certificates) cover $0.30\le c\le0.50$, which is $0.65\le p\le0.75$. The [analytic argument](N18/AnalyticRange.lean#L69) covers the rest, starting at $p=0.75$. [`N18.certified_range`](N18/CertifiedRange.lean#L15) combines both arguments for spin measurements. [`N18.certified_projective`](N18/CertifiedRange.lean#L28) then covers all finite-outcome projective settings.

## Reproduce the checks

With Python 3.9 or newer, the following command uses only the standard library. It compares the main statements, source links and certificate table in the manuscript with Lean, then calls [the independent arithmetic checker](check_intervals.py).

```sh
python3 -B check_paper.py
```

Expect 48 source references, seven strips, 57 interior knots and 1,460 endpoint rows. To run only the arithmetic check, use `python3 -B check_intervals.py`.

With Elan installed, run the following commands from the repository root. Lean and Mathlib are pinned to v4.33.0.

```sh
lake exe cache get
./verify.sh
```

The [script](verify.sh) builds the library, [audits axiom dependencies](Audit.lean), replays all 116 modules in the Lean kernel and runs [finite score tests](n18.py). The audit covers 2,355 declarations, including 1,703 theorems. It allows only `propext`, `Classical.choice` and `Quot.sound`. [The log](output/verification.txt) records the complete run and the checks repeated after the analytic file was renamed.

To compare the checked-in PDF with a new build, install Tectonic and uv and run `uv run render.py --check`. This checks the typeset text, page sizes, drawing commands and links to Lean. The PDF links use the [fixed proof revision](https://github.com/Kuprel/oqm-n18/tree/9082cf3fa4d707a97e18838f02d927606045b373). The paper and its build scripts were added after that revision.

## Credits

Brett Kuprel directed the work. The [qubit measurement reduction](N18/Quantum.lean#L12) adapts the earlier files `Qubit.lean`, `Measurement.lean` and `WernerProjectors.lean`. All required proofs are included here.

OpenAI Codex was the only AI tool used. It searched the literature, developed the arguments and certificates, wrote the Lean proofs, verification scripts and manuscript, and ran the checks. Independent review is pending.
