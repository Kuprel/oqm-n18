# One bit for partially entangled qubit pairs from 3/5 upwards

For each $p$ in $[3/5,1)$ there exists a single distribution of deterministic one-way strategies reproducing all local projective measurements on

$$
|\psi_p\rangle=\sqrt{p}\,|00\rangle+\sqrt{1-p}\,|11\rangle .
$$

Alice and Bob share a seed sampled independently of their settings. Alice sees her setting and the seed and chooses an output and a bit. Bob sees his setting, that bit and the seed. The law holds for each pair of settings, including both marginals. The [main theorem](N18/Coupled/Result.lean#L33) is `N18.three_fifths_projective`.

The [catalogue](https://openquantumproblems.com/p/N18) cites [Renner and Quintino (2023)](https://quantum-journal.org/papers/q-2023-10-24-1149/) for the one-bit protocol above approximately $0.835$. More precisely, their sufficient condition for $p<1$ is

$$
\frac{2p(1-p)}{2p-1}\log\frac p{1-p}+2(1-p)\le1 .
$$

Its equality point is approximately $0.834261756691355$. This number is a threshold for that protocol. The comparison here concerns the maximum communication in any trial. The proof below makes no claim about the average communication cost.

## Paper to Lean

Each row links directly to the declarations cited on that page of the [paper](output/pdf/N18.pdf).

| Page | Argument | Source declarations |
| ---: | --- | --- |
| 1 | State the theorem and isolate the remaining interval. | [three_fifths_projective](N18/Coupled/Result.lean#L33), [ProjectiveOneBit](N18/Projective.lean#L32), [question_iff_below_three_fifths](N18/Coupled/Result.lean#L37) |
| 2 | Reduce to spin, separate finite scores and pass to one law. | [joint_spin](N18/Quantum.lean#L229), [grouping](N18/Quantum.lean#L170), [all_projective](N18/Projective.lean#L67), [oneBit_iff_bellBound](N18/Dual.lean#L115), [of_finite_menus](N18/Compact.lean#L85) |
| 3 | Identify the steered law and prove the cut criterion. | [bornMass_law](N18/Probes.lean#L91), [paired_fee](N18/HingeCost.lean#L60), [of_offers](N18/Offers.lean#L71) |
| 4 | Normalize both offers and interpolate in the cut mass. | [north_total](N18/Extension/Laws.lean#L112), [primary_total](N18/Extension/Laws.lean#L153), [of_meanCost](N18/Extension/Test.lean#L114), [Anchor.segment](N18/Extension/Anchors.lean#L50), [slope_sum](N18/LatitudeDraw.lean#L46), [of_balance](N18/HingeTest.lean#L61), [Knot.segment](N18/HingeChord.lean#L59) |
| 5 | Prove the estimates at both ends of the cut interval. | [primary_le](N18/Extension/Anchors.lean#L76), [start_at](N18/Extension/Ends.lean#L7), [polygon_gap](N18/Extension/Projection.lean#L29), [tail_point](N18/Extension/Tail.lean#L16), [cap_integral](N18/Extension/Tail.lean#L71), [tail_bound](N18/Extension/Tail.lean#L108), [end_at](N18/Extension/Ends.lean#L18), [first_valid](N18/Knots.lean#L9), [balance_tail](N18/SmallTail.lean#L43) |
| 6 | Restore convexity by an exact correction and bound spherical averages. | [fee_at](N18/Extension/Compensated.lean#L42), [adjusted_total](N18/Extension/Compensated.lean#L24), [fee_convex](N18/Extension/Compensated.lean#L86), [pair_mix](N18/Extension/Mixture.lean#L41), [mean_upper](N18/Extension/Sweep.lean#L141), [orbit_bound](N18/OrbitNodes.lean#L51), [disk_aux](N18/Mesh.lean#L88), [latitude_upper](N18/LatitudeMesh.lean#L68) |
| 7 | Interpolate the bias between two certified endpoints. | [tangent_lower](N18/Extension/Strip.lean#L37), [tangent_upper](N18/Extension/Strip.lean#L56), [grid_valid](N18/Extension/Strip.lean#L86), [validate](N18/Extension/Table.lean#L96), [grid_valid](N18/GridValid.lean#L15), [validate](N18/IntervalProof.lean#L44) |
| 8 | Check a worked example and the integer arithmetic. | [band4](N18/Extension/Data.lean#L456), [knot4_1](N18/Extension/Checks4.lean#L16), [extend4](N18/Extension/Band4.lean#L15), [nodes_checked](N18/NodesCheck.lean#L39), [icost_eq](N18/Extension/Integer.lean#L35), [checkEntry_sound](N18/Extension/Table.lean#L61), [table_sound](N18/Table.lean#L35) |
| 9 | Define and normalize the coupled law and verify positivity. | [Q](N18/Coupled/Laws.lean#L17), [N](N18/Coupled/Laws.lean#L18), [S](N18/Coupled/Laws.lean#L19), [F](N18/Coupled/Laws.lean#L20), [H](N18/Coupled/Laws.lean#L22), [meanQ](N18/Coupled/Laws.lean#L74), [meanN](N18/Coupled/Laws.lean#L79), [meanS](N18/Coupled/Laws.lean#L85), [meanF](N18/Coupled/Laws.lean#L91), [meanH](N18/Coupled/Laws.lean#L97), [F_bounds](N18/Coupled/Positive.lean#L28), [S_bounds](N18/Coupled/Positive.lean#L65), [draw_pos](N18/Coupled/Cut.lean#L73) |
| 10 | Prove the cut inequality and interpolate along its two boundaries. | [coord](N18/Coupled/Cut.lean#L21), [cut](N18/Coupled/Cut.lean#L48), [pair_offers](N18/Coupled/Cut.lean#L80), [of_average](N18/Coupled/Test.lean#L74), [vertical](N18/Coupled/Chord.lean#L45), [along](N18/Coupled/Chord.lean#L63), [Knot.segment](N18/Coupled/Chord.lean#L87), [start](N18/Coupled/Start.lean#L28) |
| 11 | Bound the tail and restore convexity in latitude. | [cap_heights](N18/Coupled/Heights.lean#L26), [tail_point](N18/Coupled/Point.lean#L27), [cap_bound](N18/Coupled/Tail.lean#L8), [tail](N18/Coupled/Tail.lean#L40), [meanPenalty](N18/Coupled/Penalty.lean#L107), [fee_convex](N18/Coupled/Convex.lean#L42), [mean_upper](N18/Coupled/Sweep.lean#L137) |
| 12 | Check five intervals, including the two knots at the lower endpoint. | [grid_valid](N18/Coupled/Edge.lean#L105), [pairPart_eq](N18/Coupled/Angular.lean#L47), [Rule.query_eq](N18/Coupled/Prefix.lean#L106), [Rule.entry_sound](N18/Coupled/Rows.lean#L97), [check_line](N18/Coupled/Slab.lean#L90), [line1_1](N18/Coupled/Bounds1.lean#L20), [costs1_1](N18/Coupled/Initial1.lean#L12), [finish_chain](N18/Coupled/Chain.lean#L76), [coupled1](N18/Coupled/Band1.lean#L11) |
| 13 | Construct laws for the analytic part of the proof. | [tilted_cut](N18/Tilted.lean#L16), [room_envelope](N18/Room.lean#L43), [deduction_le](N18/BudgetCaps.lean#L17), [total_budget](N18/BudgetCaps.lean#L47), [offer_wedge](N18/AnalyticRange.lean#L16) |
| 14 | Clip the two projections and control their overlap. | [wedge_data](N18/WedgeData.lean#L48), [along_rate](N18/Tradeoff.lean#L36), [transverse_rate](N18/Tradeoff.lean#L65), [sharedClip_total](N18/Mutual.lean#L47), [shared_pointwise](N18/SharedBound.lean#L75), [common_exists](N18/Compensation.lean#L81) |
| 15 | Integrate a common lower bound for the upper range. | [margin_bounds](N18/Cubic.lean#L71), [reserve_total](N18/Score.lean#L39), [margin_total](N18/Budget.lean#L39), [budget_bound](N18/Budget.lean#L58), [improved](N18/Sharpen.lean#L88), [three_quarters](N18/AnalyticRange.lean#L69) |
| 16 | Prove the known endpoint and the finite obstruction criterion. | [maximally_entangled_projective](N18/Maximal.lean#L114), [three_fifths](N18/Coupled/Result.lean#L16), [not_question_iff_three_fifths_witness](N18/Coupled/Result.lean#L46) |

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

Let $m_u$ be the label marginal for input $u$. The seed offers two labels from a fixed joint law $J$. Alice selects one by sending a bit. For any subset $A$ of labels, the probability of two hits is $J(A,A)$. Whenever both hit, Alice must select a label in $A$. This gives the necessary cut inequality

$$
J(A,A)\le m_u(A).
$$

Independent offers with laws $q,e$ give $J(A,A)=q(A)e(A)$. The [coupled construction](#coupling-the-offers) below changes this probability while preserving the marginals. [Offers.lean](N18/Offers.lean) proves sufficiency for the score bound. For each row of the score and each threshold, take the labels where every possible Alice output gives a score below that threshold. The cut inequality implies that maximizing over the two offered labels and the two outputs gives at least the target score in expectation. Sum over Alice's settings to obtain the deterministic bound.

## The maximally entangled endpoint

At $p=1/2$ both offers can be uniform on the sphere. The target density is $2|w\cdot\lambda|$ where $w=(u_x,-u_y,u_z)$. For any $a\in[0,1]$ the integral of $[2|w\cdot\lambda|-2a]_+$ is exactly $(1-a)^2$, since $|w\cdot\lambda|$ is uniform on $[0,1]$. This gives the cut inequality below with $b=a$. [Maximal.lean](N18/Maximal.lean) proves this case inside the same framework. The [Toner–Bacon result](https://arxiv.org/abs/quant-ph/0304076) already gives the one-bit conclusion at this endpoint.

## Analytic range

For $p\ge3/4$, [AnalyticRange.lean](N18/AnalyticRange.lean) uses an analytic estimate on the overlap of the two proposed laws. Write $m_u=cq+r_u$ with $r_u\ge0$. For $1/2\le c\le31/50$, [Tilted.lean](N18/Tilted.lean) allows the overlap estimate to depend on the mass $a=q(A)$. For $0<a<1$ it suffices to find a function $g$ on the labels with

$$
\sum_i g_i\ge H,\qquad a g_i\le r_{u,i},\qquad
(1-a)g_i\le e_i+Hq_i-r_{u,i}.
$$

Indeed, multiply the second inequality by $1-a$ on $A$ and the third by $a$ on its complement. Summing gives the cut inequality. The endpoints follow directly from nonnegativity and $r_u\le e+Hq$. [Compensation.lean](N18/Compensation.lean) constructs the function using clipped projections and spherical caps with $H=11/10-3c/2$. [BudgetCaps.lean](N18/BudgetCaps.lean) bounds the mass needed by the second proposal. For $c>31/50$ the sufficient condition $40\le61c^2+27c$ in [Sharpen.lean](N18/Sharpen.lean) applies.

## Interval certificates for independent offers

The [original seven certificates](N18/CertifiedRange.lean#L15) cover $0.30\le c\le0.50$. The [four modified ones](N18/Extension/Result.lean#L16) extend the lower endpoint to $0.25$. This section uses one notation for both families. Put $\delta=7/500$ on the four modified intervals and $\delta=0$ on the original seven.

For a uniform unit vector $\lambda$, write $z=|\lambda_z|$, $T=Du\cdot\lambda$, $M=\max(|T|,cz)$ and $[x]_+=\max(x,0)$. Orient the line through $\lambda$ north or south according to the label. Each copy carries a full uniform probability average. Introduce

$$
R=1-2\delta+\delta z,\qquad G=\delta[2z-1]_+,\qquad
K_*=c+\delta+\frac{(1-2\delta)^2}{c+5\delta/2},\qquad Q=\min(K_*z,R+cz).
$$

| Law | North | South |
| --- | --- | --- |
| First offer $q$ | $Q+11G$ | $0$ |
| Second offer $e$ | $R+cz-Q$ | $R-cz+G$ |
| Target $m_u$ | $M+cz$ | $M-cz$ |

The [modified laws](N18/Extension/Laws.lean) move some mass toward larger absolute heights. The northern part of $e$ is triangular with mass $(c+5\delta/2)/2$. Its southern mass is the complement. The sum of the two offers has total mass two. At $\delta=0$ these identities reproduce the [original laws](N18/LatitudeDraw.lean).

For each $a\in[0,1]$ find $b$ such that

$$
\mathbb E\sum_{j=N,S}[m_j-ae_j-bq_j]_+\le(1-a)(1-b).
$$

For a cut $A$ take $a=q(A)$ and integrate the arguments of the positive parts over the complement. The result is $(1-a)(1-b)+a e(A)-m_u(A)$, proving the required cut inequality. The [formal argument](N18/Extension/Test.lean) also bounds positive parts of cell integrals by integrals of positive parts.

### From finite inequalities to the continuum

1. **Cut masses.** An interior knot $(a_i,b_i,d_i)$ satisfies the displayed inequality with an additional $d_i^2$ on the left. [Convex interpolation](N18/Extension/Anchors.lean#L50) covers the gaps when $(a_{i+1}-a_i)(b_{i+1}-b_i)\le(d_i+d_{i+1})^2$. At $a=0$ the first coefficient needs $b_0 K_*\le2c$. The [new tail estimate](N18/Extension/Tail.lean#L108) uses two spherical caps and $b=a$. The [original tail](N18/SmallTail.lean#L43) uses $b=a+2c(1-a)/(1+c)$.
2. **Directions.** [Add $(a+11b)G$ to the integrand](N18/Extension/Compensated.lean#L42) to restore convexity in latitude. Its mean is exactly $(a+11b)\delta/4$. The [angular bound](N18/Extension/Sweep.lean#L141) uses a regular polygon for longitude and outer polygons for latitude and Alice's direction. The [disk argument](N18/Mesh.lean#L88) extends the inequalities from the vertices to all directions.
3. **Bias.** One supporting line bounds $K_*$ from below and one bounds $\sqrt{1-c^2}$ from above. [Convexity between the endpoints](N18/Extension/Strip.lean) gives the whole closed interval. The two laws are allowed to depend on the state parameter.

| Bias interval | Knots | Endpoint rows | Lean |
| --- | ---: | ---: | --- |
| $[0.25,0.255]$ | 14 | 542 | [E4](N18/Extension/Band4.lean) |
| $[0.255,0.265]$ | 12 | 454 | [E3](N18/Extension/Band3.lean) |
| $[0.265,0.28]$ | 12 | 388 | [E2](N18/Extension/Band2.lean) |
| $[0.28,0.30]$ | 9 | 242 | [E1](N18/Extension/Band1.lean) |
| $[0.30,0.31]$ | 10 | 334 | [7](N18/Interval7.lean) |
| $[0.31,0.32]$ | 10 | 284 | [6](N18/Interval6.lean) |
| $[0.32,0.333333]$ | 9 | 242 | [5](N18/Interval5.lean) |
| $[0.333333,0.35]$ | 8 | 208 | [4](N18/Interval4.lean) |
| $[0.35,0.375]$ | 7 | 162 | [3](N18/Interval3.lean) |
| $[0.375,0.41]$ | 7 | 130 | [2](N18/Interval2.lean) |
| $[0.41,0.50]$ | 6 | 100 | [1](N18/Interval1.lean) |
| **Total** | **104** | **3,086** | |

All decimals are exact rationals. The [four modified tables](N18/Extension/Data.lean) and [seven original tables](N18/CertificateData.lean) are checked in the Lean kernel. [check_extension.py](check_extension.py) covers the four modified intervals independently, and [check_intervals.py](check_intervals.py) covers the original seven. Both read the integer data from Lean. [check_paper.py](check_paper.py) checks the tables, both worked examples and source references and calls all three arithmetic checkers.

[TwoThirds.lean](N18/TwoThirds.lean#L18) combines the first four original certificates with the analytic estimate. [CertifiedRange.lean](N18/CertifiedRange.lean#L15) adds three more. [Result.lean](N18/Extension/Result.lean#L16) joins these at $p=13/20$ to the four modified certificates, whose first endpoint is $p=5/8$.

The [finite score reduction](N18OneBit.lean) and [six-setting example](N18Six.lean) are auxiliary results. The proof for all settings does not rely on that example.

## Coupling the offers

Pages 9–12 of the [paper](output/pdf/N18.pdf) prove the extension to $3/5$. The argument below uses $N,S$ for the two densities denoted by $N_c,S_c$ there. Equation (1) of this section is equation (12) in the paper.

### Why dependence helps

Write $c=2p-1$, $s=\sqrt{1-c^2}$ and $D=\operatorname{diag}(s,-s,1)$. It remains to handle $1/5\le c\le1/4$. Use the two copies of the sphere from the paper, each with uniform probability measure. A point $\lambda$ has $z=|\lambda_z|$. The copies describe the northern and southern orientations of the same unoriented line. For Alice's direction $u$, put $M=\max(|Du\cdot\lambda|,cz)$. The two densities of the desired selected direction are

$$
m_N=M+cz,\qquad m_S=M-cz .
$$

They have combined mass one. In particular an entire part of the south copy, $|Du\cdot\lambda|\le cz$, has zero target density. When the second offer falls there, the first must be selected. Making the probability of that event depend on the first offer gives extra freedom.

For a measurable set $A$ of tables, it suffices that the probability of **both** offers belonging to $A$ be at most $m(A)$. In a finite menu we apply this inequality to unions of sign cells. The proof of [the score bound](N18/Coupled/Cut.lean) integrates the maximum of two payoffs against the joint law. [The cell argument](N18/Coupled/Test.lean#L74) and the separation and compactness steps in the paper then give the simultaneous protocol.

### The sampling law

All decimal coefficients here are exact. Write $r_t=[z-t]_+$. The first offer has density $q=(Q,0)$ on the two copies. The second has marginal $e=(N,S)$. The signed terms are $f=(F,0)$ and $h=(0,H)$, with

$$
\begin{aligned}
Q&=4.51505248z-4.22r_{0.228},\\
N&=4.31[0.228-z]_++(c-0.2)z,\\
S&=1-0.009620416(2-z-2r_{0.5})-cz,\\
F&=1.249(0.80045792990224Q-26.466054024r_{0.287}+26.171001544r_{0.327}),\\
H&=0.72-4.35z+6.325r_{0.2}-2.875r_{0.4}-1.065r_{0.6}+1.685r_{0.8}.
\end{aligned}
$$

Use the joint law $J=q\otimes e+f\otimes h$. Since $z$ is uniform on $[0,1]$, the mean of $r_t$ is $(1-t)^2/2$. The [normalizations](N18/Coupled/Laws.lean) give $\int Q=1$, $\int N=0.11202552+(c-0.2)/2$, $\int S=1-\int N$ and $\int F=\int H=0$. Checking each linear piece gives $Q,N\ge0$, $-Q/4\le F\le Q$ and $S+H,S-H/4\ge0$. Hence $J$ is [nonnegative](N18/Coupled/Positive.lean) and has the asserted marginals.

### The cut now has two coordinates

Put $a=q(A)$ and $v=f(A)$. Applying the bounds on $f$ to $A$ and its complement gives

$$
\ell(a)=\max(-a/4,a-1)\le v\le \min(a,(1-a)/4)=h_*(a).
$$

The joint probability is $J(A,A)=a e(A)+v h(A)$. For any $a,v,u$ it suffices to find $b,g$ for which

$$
\mathbb E\left([M+cz-aN-bQ-gF]_+ + [M-cz-aS-vH]_+\right)
\le (1-a)(1-b)+vg. \tag{1}
$$

Indeed, integrate the two expressions inside the positive parts over $A^c$ on their respective copies. Their sum is $(1-a)(1-b)+vg+J(A,A)-m(A)$. Taking positive parts and integrating over the entire space can only increase this sum. This is the [two-coordinate cut lemma](N18/Coupled/Cut.lean#L48).

A knot stores $a,b,g$ and a reserve $m^2$ subtracted on the right side of (1), where the scalar $m$ here is unrelated to the selected law. Use the same $b,g$ for both endpoints of the $v$ interval. Convexity supplies intermediate $v$. Between consecutive knots $i,j$, interpolate all four coordinates $a,v,b,g$ on each boundary line of the polygon. The only nonlinearity on the right is bilinear, so it suffices to check

$$
(a_j-a_i)(b_j-b_i)+(v_j-v_i)(g_j-g_i)\le(m_i+m_j)^2.
$$

For interpolation weight $\theta$, the reserve left over is at least $((1-\theta)m_i-\theta m_j)^2$. The knots include $a=1/5,4/5$ where the boundary lines change. The [chord proof](N18/Coupled/Chord.lean) uses both boundaries at each step.

### Two analytic bounds

At $a=0$, take $b=0.5828c$, $g=-0.14c$. The piecewise linear inequality $0.5828Q-0.14F\le2z$ makes both positive parts in (1) equal their arguments. The [initial knot](N18/Coupled/Start.lean) follows by integration.

For $a=1-\epsilon$ with $0\le\epsilon\le0.008$, take $b=1-1.8\epsilon$ and $g=0.08\epsilon$. On the boundary write $v=k\epsilon$ with $k=-1$ or $1/4$. The [projection estimate](N18/Extension/Projection.lean#L29) gives a unit axis $w$ for which

$$
 |Du\cdot\lambda|\le1-s^2(1-|w\cdot\lambda|)-\tfrac{c^2}{2}G,
 \qquad G=1-z/2-r_{0.5}.
$$

Define $R_N=Q+N-cz-1+0.02G$, $R_S=S+cz-1+0.02G$, both independent of $c$ and nonnegative. For the two cap heights use $U=N|_{c=0.25}+1.8Q-0.08F-125R_N$ and $V=S|_{c=0.2}-kH-125R_S$. The [linear inequalities](N18/Coupled/Heights.lean) give $U,V\le j$ and $U+V\le j+r$, with the values below.

| $k$ | $j$ | $r$ |
| --- | --- | --- |
| $-1$ | $1.61$ | $0.75$ |
| $1/4$ | $1.59$ | $0.89$ |

With $X=s^2(|w\cdot\lambda|-1)$ the two positive parts in (1) [sum to at most](N18/Coupled/Point.lean) $[X+j\epsilon]_++[X+r\epsilon]_+$. Since $|w\cdot\lambda|$ is uniform, their total expectation is bounded by $\epsilon^2(j^2+r^2)/(2s^2)$. This is at most $\epsilon^2(1.8+0.08k)$, as $s^2\ge15/16$. This proves the [whole tail](N18/Coupled/Tail.lean#L40).

### Five interval certificates

Between the analytic bounds the coefficients change slope at several latitudes. For $|a|,|v|,|b|,|g|\le1$ adding the following function to the integrand of (1) restores the [convexity needed for the polygon bound](N18/Coupled/Penalty.lean).

$$
20r_{0.228}+60r_{0.287}+60r_{0.327}+r_{0.5}+10\sum_{i=1}^4 r_{i/5}.
$$

Its mean is exactly $40.92378$. Every latitude polygon contains all eight breakpoints, so its trapezoid sum has exactly the same value. As on page 6, the [angular orbit and latitude polygon](N18/Coupled/Sweep.lean) bound the spherical integral. A second polygon covers all Alice tilts. Across each bias interval, $b,g$ interpolate affinely, and a supporting line bounds $s$ from above. The two thresholds inside (1) are affine in $c,b,g$ at fixed $a,v,z$. The paired longitude cost is convex in these variables and the projection, and nondecreasing in the transverse amplitude. This proves [the bias interpolation](N18/Coupled/Edge.lean).

| Bias interval | Positive knots | Endpoint rows | Lean proof |
| --- | ---: | ---: | --- |
| $[0.2000,0.2075]$ | 30 | 3,108 | [Band 1](N18/Coupled/Band1.lean) |
| $[0.2075,0.2160]$ | 27 | 2,808 | [Band 2](N18/Coupled/Band2.lean) |
| $[0.2160,0.2260]$ | 24 | 2,464 | [Band 3](N18/Coupled/Band3.lean) |
| $[0.2260,0.2370]$ | 22 | 2,136 | [Band 4](N18/Coupled/Band4.lean) |
| $[0.2370,0.2500]$ | 21 | 1,984 | [Band 5](N18/Coupled/Band5.lean) |
| **Total** | **124** | **12,500** | [Assembly](N18/Coupled/Chain.lean) |

Each row fixes a knot, a bias endpoint, a $v$ endpoint and an Alice vertex. To verify a row, let $X\ge0$ be the axial projection, $BY_i\ge0$ the transverse projections for decreasing cosine nodes $Y_i$, $L=cz$, and $W$ one of the two thresholds subtracted from $M$ in (1). Put $T=\max(L,W)$. The [paired sum](N18/Coupled/Angular.lean) at a latitude is

$$
\sum_{i=1}^n\sum_{\pm}[\max(|X\pm BY_i|,L)-W]_+
=2n([L-W]_++[X-T]_+)
 +\sum_i[BY_i-|X-T|]_+ +\sum_i[BY_i-X-T]_+ .
$$

The two final sums each use an initial segment of the sorted list. A [verified binary search](N18/Coupled/Prefix.lean) finds its sum and length. The [integer formulas](N18/Coupled/Integer.lean) use denominator $10^{36}$ for densities and $10^{42}$ for costs. [Row correctness](N18/Coupled/Rows.lean) and [the four corners of a knot](N18/Coupled/Slab.lean) connect those integers to (1).

The [coupled arithmetic checker](check_coupled.py) reads the Lean data directly. Its 983,968 latitude evaluations give a smallest row margin after the interpolation reserve of approximately $1.53\times10^{-10}$. It uses integer and rational arithmetic for acceptance. [The result](N18/Coupled/Result.lean#L16) joins the five bands with the earlier bound at $p=5/8$.

## What would finish the problem

[Result.lean](N18/Coupled/Result.lean#L37) gives the remaining interval and the [finite witness criterion](N18/Coupled/Result.lean#L46). A positive solution needs a one-bit law for every remaining $1/2<p<3/5$. A negative solution needs one such $p$, a finite list of tests and real weights with a score strictly higher for the quantum law than for every deterministic one-bit plan. Either conclusion settles the [original question](N18/Problem.lean).
