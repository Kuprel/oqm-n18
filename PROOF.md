# One bit for partially entangled qubit pairs from 13/20 upwards

For each $p$ in $[13/20,1)$ there exists a single distribution of deterministic one-way strategies reproducing all local projective measurements on

$$
|\psi_p\rangle=\sqrt{p}\,|00\rangle+\sqrt{1-p}\,|11\rangle .
$$

Alice and Bob share a seed sampled independently of their settings. Alice sees her setting and the seed and chooses an output and a bit. Bob sees his setting, that bit and the seed. The law holds for each pair of settings, including both marginals. The [main theorem](N18/CertifiedRange.lean#L28) is `N18.certified_projective`.

The [catalogue](https://openquantumproblems.com/p/N18) cites [Renner and Quintino (2023)](https://quantum-journal.org/papers/q-2023-10-24-1149/) for the one-bit protocol above approximately $0.835$. More precisely, their sufficient condition for $p<1$ is

$$
\frac{2p(1-p)}{2p-1}\log\frac p{1-p}+2(1-p)\le1 .
$$

Its equality point is approximately $0.834261756691355$. This number is a threshold for that protocol. The comparison here concerns the maximum communication in any trial. The proof below makes no claim about the average communication cost.

## Paper to Lean

Each row links directly to the declarations cited on that page of the [paper](output/pdf/N18.pdf).

| Page | Argument | Source declarations |
| ---: | --- | --- |
| 1 | State the simultaneous law and the unresolved interval. | [certified_projective](N18/CertifiedRange.lean#L28), [ProjectiveOneBit](N18/Projective.lean#L32), [question_iff_remaining](N18/CertifiedRange.lean#L33) |
| 2 | Reduce projective settings to spin, separate finite scores and use compactness. | [joint_spin](N18/Quantum.lean#L229), [grouping](N18/Quantum.lean#L170), [all_projective](N18/Projective.lean#L67), [oneBit_iff_bellBound](N18/Dual.lean#L115), [of_finite_menus](N18/Compact.lean#L85) |
| 3 | Obtain the steered law and prove the two-offer criterion. | [bornMass_law](N18/Probes.lean#L91), [paired_fee](N18/HingeCost.lean#L60), [of_offers](N18/Offers.lean#L71) |
| 4 | Bound the positive parts, interpolate and cover both tails. | [slope_sum](N18/LatitudeDraw.lean#L46), [of_balance](N18/HingeTest.lean#L61), [first_valid](N18/Knots.lean#L9), [Knot.segment](N18/HingeChord.lean#L59), [pole_gap](N18/PoleGap.lean#L12), [balance_tail](N18/SmallTail.lean#L43) |
| 5 | Replace spherical averages with finite upper bounds. | [fee_convex](N18/Tariff.lean#L43), [orbit_bound](N18/OrbitNodes.lean#L51), [sweep_upper](N18/SweepBound.lean#L54), [disk_aux](N18/Mesh.lean#L88), [latitude_upper](N18/LatitudeMesh.lean#L68), [balance_upper](N18/AngularArea.lean#L51) |
| 6 | Check the integer enclosures and interval certificates. | [nodes_checked](N18/NodesCheck.lean#L39), [table_sound](N18/Table.lean#L35), [grid_valid](N18/GridValid.lean#L15), [validate](N18/IntervalProof.lean#L44), [interval7](N18/Interval7.lean#L17) |
| 7 | Construct the two proposals for the middle range. | [tilted_cut](N18/Tilted.lean#L16), [room_envelope](N18/Room.lean#L43), [deduction_le](N18/BudgetCaps.lean#L17), [total_budget](N18/BudgetCaps.lean#L47), [offer_wedge](N18/AnalyticRange.lean#L16) |
| 8 | Bound the common clipped projection. | [wedge_data](N18/WedgeData.lean#L48), [along_rate](N18/Tradeoff.lean#L36), [transverse_rate](N18/Tradeoff.lean#L65), [sharedClip_total](N18/Mutual.lean#L47), [shared_pointwise](N18/SharedBound.lean#L75), [common_exists](N18/Compensation.lean#L81) |
| 9 | Integrate the overlap for the upper range. | [margin_bounds](N18/Cubic.lean#L71), [reserve_total](N18/Score.lean#L39), [margin_total](N18/Budget.lean#L39), [budget_bound](N18/Budget.lean#L58), [improved](N18/Sharpen.lean#L88), [three_quarters](N18/AnalyticRange.lean#L69) |
| 10 | Prove the known endpoint and characterize a finite obstruction. | [maximally_entangled_projective](N18/Maximal.lean#L114), [certified_range](N18/CertifiedRange.lean#L15), [not_question_iff_witness](N18/CertifiedRange.lean#L43) |

## From a finite test to one shared probability law

For a fixed $p$, write $c=2p-1$ and $s=2\sqrt{p(1-p)}$. With spin directions $u,v$ and signs $\alpha,\beta\in\{-1,1\}$ the joint probabilities are

$$
P(\alpha,\beta\mid u,v)
=\frac{1+\alpha c u_z+\beta c v_z+
\alpha\beta\big(u_zv_z+s(u_xv_x-u_yv_y)\big)}4.
$$

[Quantum.lean](N18/Quantum.lean) expands the matrix expression for these probabilities. Every finite qubit projective measurement is a relabeling of a spin measurement, possibly merging the two outcomes or including zero projectors. [Projective.lean](N18/Projective.lean) lifts a simultaneous spin protocol to all such measurements.

For a finite collection of tests, every deterministic strategy gives a vector of zeros and ones indicating which tests it passes. A test specifies two directions and two desired outputs. The set of possible vectors is finite. By separation, the target probabilities belong to their convex hull if every linear score on the target is at most its largest deterministic value. The score can depend on both outcomes. Individual deterministic strategies may signal from Alice to Bob.

[Dual.lean](N18/Dual.lean) proves this reduction. [Compact.lean](N18/Compact.lean) puts all deterministic response tables in a compact product of finite spaces. Each test event depends on finitely many coordinates and is both open and closed. Thus each probability constraint defines a closed set of laws on the tables. Every finite intersection is nonempty, so compactness gives one law satisfying every constraint. The response functions are measurable in the seed for each fixed direction. The argument does not construct a sampler or prove joint measurability in the seed and the direction.

## How the two offers work

For finite sets of settings, split the sphere into cells on which the signs of all relevant projections agree. Include Bob's directions, the pole and both conditional Bloch directions for each of Alice's settings. [Steering.lean](N18/Steering.lean), [Coordinates.lean](N18/Coordinates.lean) and [Probes.lean](N18/Probes.lean) give a target distribution over Alice's outcome and a label specifying Bob's responses. The integral over each cell is exact.

Let $m_u$ be the label marginal for input $u$. The seed offers two labels drawn independently from fixed laws $q,e$. Alice selects one by sending a bit. For any subset $A$ of labels, both proposed labels belong to $A$ with probability $q(A)e(A)$. A necessary condition is therefore

$$
q(A)e(A)\le m_u(A).
$$

[Offers.lean](N18/Offers.lean) proves sufficiency for the score bound. For each row of the score and each threshold, take the labels where every possible Alice output gives a score below that threshold. The cut inequality implies that maximizing over the two offered labels and the two outputs gives at least the target score in expectation. Sum over Alice's settings to obtain the deterministic bound.

## The maximally entangled endpoint

At $p=1/2$ both offers can be uniform on the sphere. The target density is $2|w\cdot\lambda|$ where $w=(u_x,-u_y,u_z)$. For any $a\in[0,1]$ the integral of $[2|w\cdot\lambda|-2a]_+$ is exactly $(1-a)^2$, since $|w\cdot\lambda|$ is uniform on $[0,1]$. This gives the cut inequality below with $b=a$. [Maximal.lean](N18/Maximal.lean) proves this case inside the same framework. The [Toner–Bacon result](https://arxiv.org/abs/quant-ph/0304076) already gives the one-bit conclusion at this endpoint.

## Analytic range

For $p\ge3/4$, [AnalyticRange.lean](N18/AnalyticRange.lean) uses an analytic estimate on the overlap of the two proposed laws. Write $m_u=cq+r_u$ with $r_u\ge0$. For $1/2\le c\le31/50$, [Tilted.lean](N18/Tilted.lean) allows the overlap estimate to depend on the mass $a=q(A)$. For $0<a<1$ it suffices to find a function $g$ on the labels with

$$
\sum_i g_i\ge H,\qquad a g_i\le r_{u,i},\qquad
(1-a)g_i\le e_i+Hq_i-r_{u,i}.
$$

Indeed, multiply the second inequality by $1-a$ on $A$ and the third by $a$ on its complement. Summing gives the cut inequality. The endpoints follow directly from nonnegativity and $r_u\le e+Hq$. [Compensation.lean](N18/Compensation.lean) constructs the function using clipped projections and spherical caps with $H=11/10-3c/2$. [BudgetCaps.lean](N18/BudgetCaps.lean) bounds the mass needed by the second proposal. For $c>31/50$ the sufficient condition $40\le61c^2+27c$ in [Sharpen.lean](N18/Sharpen.lean) applies.

## Interval certificates

The interval certificates cover the lower range by a different choice of the two laws.

Here is the spherical notation for [LatitudeDraw.lean](N18/LatitudeDraw.lean) and [HingeCost.lean](N18/HingeCost.lean). Use normalized uniform surface measure on unit vectors $\lambda$. Each vector has two copies, labeled $N$ and $S$ according to whether the sign response at the pole is positive or negative. Set

$$
z=|\lambda_z|,\quad T=s(u_x\lambda_x-u_y\lambda_y)+u_z\lambda_z,\quad
M=\max(|T|,cz),\quad Q=\min((c+1/c)z,1+cz).
$$

The densities below are relative to uniform measure on each copy, with the two contributions added.

| Law | $N$ | $S$ |
| --- | --- | --- |
| First offer $q$ | $Q$ | $0$ |
| Second offer $e$ | $1+cz-Q$ | $1-cz$ |
| Target $m_u$ | $M+cz$ | $M-cz$ |

For each $a\in[0,1]$, find a real $b$ such that

$$
\sum_{j\in\{N,S\}}\int [m_{u,j}-a e_j-b q_j]_+\,d\lambda
\ \le\ (1-a)(1-b),\qquad [x]_+=\max(x,0).
$$

To see why this suffices, set $a=q(A)$ and integrate the expression inside the positive part over the complement of $A$. Rearranging yields the cut inequality. Taking positive parts after grouping into cells can only decrease the left side. [HingeTest.lean](N18/HingeTest.lean) proves that this integral condition implies the required one-bit simulation.

The certificate needs to cover the continuous variables $u,c,a$. It does so in three steps.

1. **Directions.** A finite angular average bounds the integral over longitude. Two outer polygons bound the latitude and Alice's direction. Edge determinant tests ensure that every segment stays outside the unit disk. Convexity then extends the vertex bounds to the disk. See [OrbitNodes](N18/OrbitNodes.lean), [Mesh](N18/Mesh.lean) and [AngularArea](N18/AngularArea.lean).
2. **Bias.** Within each interval a tangent bounds $c+1/c$ from below and a supporting line bounds $\sqrt{1-c^2}$ from above. Convexity extends the two endpoint tests throughout that interval. See [IntervalGrid](N18/IntervalGrid.lean) and [GridValid](N18/GridValid.lean).
3. **Cut mass.** A knot $(a_i,b_i,m_i)$ satisfies the integral bound with an additional $m_i^2$ on the left. The integral is convex in $(a,b)$. Between consecutive knots the difference between the interpolated right side and the desired quadratic is absorbed by the margins when $(a_{i+1}-a_i)(b_{i+1}-b_i)\le(m_i+m_{i+1})^2$. [HingeChord.lean](N18/HingeChord.lean) proves this interpolation. [Knots.lean](N18/Knots.lean) and [SmallTail.lean](N18/SmallTail.lean) treat $a=0$ and $1-a\le c/2$ analytically.

| Closed interval for $c=2p-1$ | Interior knots | Lean proof |
| --- | ---: | --- |
| $[0.30,0.31]$ | 10 | [Interval7](N18/Interval7.lean) |
| $[0.31,0.32]$ | 10 | [Interval6](N18/Interval6.lean) |
| $[0.32,0.333333]$ | 9 | [Interval5](N18/Interval5.lean) |
| $[0.333333,0.35]$ | 8 | [Interval4](N18/Interval4.lean) |
| $[0.35,0.375]$ | 7 | [Interval3](N18/Interval3.lean) |
| $[0.375,0.41]$ | 7 | [Interval2](N18/Interval2.lean) |
| $[0.41,0.5]$ | 6 | [Interval1](N18/Interval1.lean) |

All decimal endpoints in the table are exact rationals. The lower bias $3/10$ corresponds to $p=13/20$. The first interior knot on each of the three lowest strips uses a direction polygon adapted to the available margin. This puts more vertices near the most demanding directions. Numerical search was used to choose data. [CertificateData.lean](N18/CertificateData.lean) certifies the enclosures, and [IntervalProof.lean](N18/IntervalProof.lean) connects the integer tests to the integral bound. Lean checks the tables with `decide +kernel`. The [Python checker](check_intervals.py) independently evaluates the finite arithmetic.

[TwoThirds.lean](N18/TwoThirds.lean#L18) combines strips 1–4 with the analytic estimate. [CertifiedRange.lean](N18/CertifiedRange.lean#L15) adds strips 5–7. The common endpoint of the analytic and certificate arguments is $p=3/4$. The lower endpoint of the combined argument is $p=13/20$.

The [finite score reduction](N18OneBit.lean) and [six-setting example](N18Six.lean) are auxiliary results. The proof for all settings does not rely on that example.

## What would finish the problem

[CertifiedRange.lean](N18/CertifiedRange.lean) proves both equivalences. A positive solution needs a one-bit law for every remaining $1/2<p<13/20$. A negative solution needs one such $p$, a finite list of tests and real weights with a score strictly higher for the quantum law than for every deterministic one-bit plan. Either conclusion settles the [original question](N18/Problem.lean).
