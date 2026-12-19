# One bit for partially entangled qubit pairs

[Proof guide](PROOF.md) · [Main theorem](N18/Extension/Result.lean#L31) · [Submission #163](https://github.com/jpbruneton/open_quantum_problems/issues/163)

**Partial progress on [Open Quantum Problems N18](https://openquantumproblems.com/p/N18).** For every **5/8 ≤ p < 1**, shared randomness and at most one bit from Alice to Bob per trial suffice to reproduce exactly the joint outcomes of all local finite-outcome projective measurements on

$$
|\psi_p\rangle=\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle.
$$

The new sufficient endpoint is **5/8 = 0.625**, inclusive. This extends the [previous 13/20 result](https://github.com/Kuprel/oqm-n18/tree/2f28f6d32407a5736b90f9cd7b8f97cc1f214a0a). Protocol 5 of [Renner and Quintino, Quantum 7, 1149 (2023)](https://quantum-journal.org/papers/q-2023-10-24-1149/) has a cutoff near 0.83426. The [known case at 1/2](https://doi.org/10.1103/PhysRevLett.91.187904) is [proved separately](N18/Maximal.lean#L114). The [remaining interval](N18/Extension/Result.lean#L35) is **1/2 < p < 5/8**. Optimality is open.

For each fixed state, [one protocol and one probability law](N18/Projective.lean#L32) work simultaneously for every pair of settings. The functions are measurable in the shared seed for each fixed input. The compactness proof gives existence. It supplies neither a sampler for the global law nor a joint measurability guarantee in seeds and settings.

## How the bound is assembled

Write $c=2p-1$. In the finite-setting proof, Alice chooses between two random tables of Bob's replies. The key estimate bounds the probability that both tables lie in any given set. The [proof guide](PROOF.md#interval-certificates) explains how the laws of the two tables change as $c$ decreases.

| State parameter $p$ | Bias $c$ | Proof |
| --- | --- | --- |
| $[5/8,13/20]$ | $[0.25,0.30]$ | [Modified sampling laws](N18/Extension/Laws.lean), a [convexity correction](N18/Extension/Compensated.lean) and [four new certificates](N18/Extension/Data.lean) |
| $[13/20,3/4]$ | $[0.30,0.50]$ | [Seven earlier certificates](N18/CertifiedRange.lean#L15) |
| $[3/4,1)$ | $[0.50,1)$ | [Analytic overlap estimate](N18/AnalyticRange.lean#L69) |

[`N18.five_eighths`](N18/Extension/Result.lean#L16) combines the three arguments for spin measurements. [`N18.five_eighths_projective`](N18/Extension/Result.lean#L31) then covers all finite-outcome projective settings.

## Checking this proof revision

This revision contains the Lean proof and the guide for 5/8. The typeset paper, manuscript checks and verification record in this particular tree still belong to the [13/20 revision](https://github.com/Kuprel/oqm-n18/tree/2f28f6d32407a5736b90f9cd7b8f97cc1f214a0a). See the [complete release](https://github.com/Kuprel/oqm-n18) for the paper with links back to this source.

With Elan and Python 3.9 or newer installed, run the following commands from the repository root. Lean and Mathlib are pinned to v4.33.0.

```sh
lake exe cache get
./verify.sh
python3 -B check_intervals.py
python3 -B check_extension.py
```

The two Python programs use integer arithmetic to check all eleven intervals. The Lean proof covers the arithmetic, the continuous estimates and the passage from finite scores to all settings.

## Credits

Brett Kuprel directed the work. The [qubit measurement reduction](N18/Quantum.lean#L12) adapts the earlier files `Qubit.lean`, `Measurement.lean` and `WernerProjectors.lean`. All required proofs are included here.

OpenAI Codex was the only AI tool used. It searched the literature, developed the arguments and certificates, wrote the Lean proofs, verification scripts and manuscript, and ran the checks. Independent review is pending.
