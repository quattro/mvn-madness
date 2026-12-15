# Lean proofs for the Gaussian endpoint problem

[Theorem 1.1](GaussianEndpoint/BivariateDomain.lean) gives a nonempty open set of bivariate Gaussian endpoint pairs on which the constant-speed minimizing path is unique. Neither its midpoint nor its length admits a formula in the sense of [Definition 1.3](GaussianEndpoint/DomainFormulas.lean) on any nonempty open subset. There is a fixed $s>0$ such that no admissible formula on any such subset returns both observations at absolute lengths $s$ and $2s$.

[Corollary 1.2](GaussianEndpoint/HigherDomain.lean) excludes formulas for distance, midpoint and both path evaluators on the entire domain of nonsingular pairs in every dimension $2+n$. The proof uses a product family of endpoints. Competing curves may have arbitrary cross-covariances consistent with positive definiteness. The open-set conclusion concerns dimension two.

The standardized witness has source $N(0,I_2)$ and target $N((\varepsilon,\varepsilon),\operatorname{diag}(t,2))$, with small fixed $\varepsilon\ne 0$ and $t$ near 8. The [minimizing coordinate](GaussianEndpoint/EndpointOrder.lean) on this family has algebraic differential order exactly two. The [scalar Gaussian certificate](GaussianEndpoint/ScalarGaussian.lean) constructs an elementary geodesic and proves its length formula.

## Building and auditing

Run the following from this directory with the toolchain specified in [lean-toolchain](lean-toolchain).

```sh
lake build GaussianEndpoint
lake env lean GaussianEndpoint.lean
lake env leanchecker --fresh GaussianEndpoint
```

The first command builds the manuscript library. The second prints the axioms used by its principal results. Lean’s standard foundations include `propext`, `Classical.choice` and `Quot.sound`. The [aggregate file](GaussianEndpoint.lean) lists the declarations being audited. The third command replays the aggregate and its imported declarations from an empty kernel environment. It uses the Lean kernel and may take several minutes.

## Correspondence with the manuscript

All declaration names below are relative to the namespace `GaussianEndpoint`. The domain theorems use the quantifiers of the [manuscript](../paper/manuscript.pdf), including the freedom to choose a smaller regular subinterval on each affine segment.

| Manuscript statement | Lean declaration |
| --- | --- |
| Theorem 1.1 (midpoint and distance) | [FullEndpoint.local_obstruction](GaussianEndpoint/BivariateDomain.lean) quantifies over every nonempty open subset of $U$ and every choice of constant-speed minimizers there. |
| Corollary 1.2 (all endpoint pairs) | [Marginal.all_pairs_no_formula](GaussianEndpoint/HigherDomain.lean) quantifies over all pairs with positive-definite covariances in dimension $2+n$. It uses [Marginal.all_dimensions](GaussianEndpoint/HigherEndpoint.lean) on the product family. |
| Definition 1.3 (admissible formulas) | [Domain.Tower](GaussianEndpoint/ManuscriptTower.lean) specifies the three field extensions. [Domain.RegularAt, Domain.AdmissibleOn and Domain.AdmissibleEvaluatorOn](GaussianEndpoint/DomainFormulas.lean) specify the finite choices of regular branches, the subinterval condition and the domain of each fixed evaluation. |
| Proposition 3.1 (fixed arc lengths) | [FullEndpoint.fixed_length_obstruction](GaussianEndpoint/BivariateDomain.lean) proves Theorem 1.1 and the joint exclusion at $s,2s$ on the same $U$, with $2s<d_{\mathrm F}(p,q)$ throughout $U$. |
| Evaluators and dense open domains | [FullEndpoint.evaluator_obstruction and FullEndpoint.dense_open_obstruction](GaussianEndpoint/BivariateDomain.lean) exclude all four formulas on any open domain meeting the witness set, in particular any dense open domain. |
| Theorem 4.1 (the minimizing coordinate) | [Domain.minimizing_coordinate](GaussianEndpoint/DomainFormulas.lean) gives transcendence over every tower in Definition 1.3. [FieldCopies.all_witness and FieldCopies.all_normalized](GaussianEndpoint/AdmissibleEndpoint.lean) prove the obstruction for a larger class on the standardized family and with the parameters varying independently near the witness with $uv>0$. |
| Proposition 4.6 (differential order) | [EndpointOrder.minimizing_fiber_exact_order](GaussianEndpoint/EndpointOrder.lean) proves that $Dw$ is transcendental over $\mathbb C(t,w)$ and $D^2w$ is algebraic over $\mathbb C(t,w,Dw)$. |

### From germs to endpoint domains

1. [Domain.Tower.cover](GaussianEndpoint/ManuscriptTower.lean) places each manuscript tower inside a [field covered by the obstruction](GaussianEndpoint/AdmissibleTower.lean). The latter permits the inclusion (4.2) for algebraically closed overfields in place of strong normality and the differential equations (4.6) in place of the local inverse identity.
2. [Domain.RegularAt.hasScalarFormula](GaussianEndpoint/DomainFormulas.lean) converts finite lists of complex analytic branches into the [real scalar formulas](GaussianEndpoint/EndpointFormulas.lean) used by the line theorems. The imaginary part of each branch either vanishes locally or has no zeros on a sufficiently small punctured interval. In the latter case the branch cannot supply the real output there.
3. [FullEndpoint.open_endpoint_lines](GaussianEndpoint/FullEndpoint.lean) supplies an affine line through each pair in $U$ and obstructions at every nearby parameter. The ten [input coordinates](GaussianEndpoint/FullDistance.lean) on the line generate $\mathbb C(t)$. Even the derivative of the distance along this line is excluded. [FullEndpoint.dense_open_lines](GaussianEndpoint/FullEndpoint.lean) locates a segment inside any dense open domain.
4. [Domain.AdmissibleOn.exists_common_center](GaussianEndpoint/DomainFormulas.lean) applies the subinterval condition twice. It obtains a point where both evaluations have local formulas and the obstruction still holds. The two evaluations may use independent towers and branch selections. The same file shows in `Domain.admissible_affine` that every affine function of the input entries satisfies the definition.

### Proof components

The tables follow the [manuscript](../paper/manuscript.pdf) in order. Where the arguments differ, the last column identifies what Lean proves and how.

#### Section 2. The bivariate endpoint condition

| Result | Manuscript argument | Lean proof and scope |
| --- | --- | --- |
| Lift and metric, (2.2)–(2.3) | Block Cholesky decomposition separates the Fisher and vertical terms. | [LiftGeometry](GaussianEndpoint/LiftGeometry.lean) and [Witness](GaussianEndpoint/Witness.lean) verify positive definiteness, the exchange identity and the trace identities. [HorizontalPaths](GaussianEndpoint/HorizontalPaths.lean) integrates the skew velocity to preserve length. |
| Distance to the fiber, (2.4) | The matrix power curve minimizes length. Growth of the energy gives a minimum over the fiber. | [FisherDistance.distance_eq_fiber](GaussianEndpoint/FisherDistance.lean) proves equality of the two infima for every positive diagonal target. [NormalizedWitness.analytic_minimizer](GaussianEndpoint/NormalizedWitness.lean) proves attainment and uniqueness near the witness with $uv>0$. [FisherUniqueness](GaussianEndpoint/FisherUniqueness.lean) identifies the horizontal lift of any constant-speed minimizer. |
| Spectral reduction and Lemma 2.1 | Symmetry extends the energy derivatives through spectral collisions. Sign bounds confine the critical points to the implicit function neighborhood. | [SpectralEnergy](GaussianEndpoint/SpectralEnergy.lean) factors the characteristic polynomial. [NormalizedWitness.regular](GaussianEndpoint/NormalizedWitness.lean) proves $2<y<3<x$ throughout the real fiber for endpoint parameters near $(8,2,0,0)$. The [stationarity proof](GaussianEndpoint/Stationarity.lean) uses separated roots to establish a unique analytic minimizer. |
| Recovery from the ratio, Section 2.4 | The expansion (2.10) at infinity proves that $R^2+R^{-2}$ is nonconstant in $w$. | [NormalizedRatio](GaussianEndpoint/NormalizedRatio.lean) uses $(R+R^{-1})^2$, which differs by 2. Cross-multiplication at $w=0,1$ proves nonconstancy. [BranchGerms](GaussianEndpoint/BranchGerms.lean) supplies the stationary and logarithmic derivative identities on the minimizing branch. |
| Proposition 2.3 (projected midpoint) | The principal square root yields $m=N(2/3,29/24)$ off the minimizing semicircle. | [Nielsen.principal_root and Nielsen.midpoint_off_arc](GaussianEndpoint/Nielsen.lean) verify the matrix factors, principal square root and projection. The proof of positivity uses a triangular factorization. `Nielsen.path_gap` bounds the length of every scalar $C^1$ curve through $m$ using [ScalarGaussian.geodesic_minimizes](GaussianEndpoint/ScalarGaussian.lean) on both subintervals. |
| Corollary 2.4 (error under subdivision) | Both the unsplit estimate and any sum retaining $m$ exceed $1.001\,d_{\mathrm F}(p,q)$. | [Nielsen.jeffreys_bound, Nielsen.detour_gap and Nielsen.subdivision_gap](GaussianEndpoint/Nielsen.lean) prove the scalar segment bound, the strict distance inequality and the conclusion for all finite outputs. The proof allows arbitrary later splits and either stopping decision. |

The scalar calculation uses [Algorithms 1 and 2 of arXiv:2307.10644v3](https://arxiv.org/pdf/2307.10644v3#page=6) in exact arithmetic. It proves a bound for any finite subdivision of the specified form without assuming termination. The identification of even uniform partitions with such subdivisions, the printed factor order in the [conference paper](https://proceedings.mlr.press/v221/nielsen23b/nielsen23b.pdf#page=4), the choice of zero skew-symmetric part in Remark 2.2 and the extensions in Remark 2.5 are discussed in the manuscript. None of these comparisons enter the proof of Theorem 1.1.

#### Section 3. Endpoint observables

| Result | Manuscript argument | Lean proof and scope |
| --- | --- | --- |
| Finite choice of branches | A product of differences vanishes as an analytic germ, so one factor vanishes. | [FiniteSelection](GaussianEndpoint/FiniteSelection.lean) uses isolated zeros for the distance. For Gaussian outputs [FiniteMenu](GaussianEndpoint/FiniteMenu.lean) chooses a branch along an [ultrafilter](GaussianEndpoint/OutputGermField.lean) refining the punctured neighborhoods. This works even when the sampling fraction varies without regularity. |
| Combining the towers | Adjoin all scalar branches in a common field of germs. | [AdmissibleTower](GaussianEndpoint/AdmissibleTower.lean) proves stability under extension of the base and finite composita. [IndependentSamples](GaussianEndpoint/IndependentSamples.lean) allows independent branch choices and towers for each coordinate and evaluation. |
| Midpoint and Proposition 3.1 | Squaring the lift recovers the missing coordinate algebraically. For the two observations a nonzero derivative of the commutator shows that the polynomial in $W$ is nonzero. | [FisherMidpointOutput](GaussianEndpoint/FisherMidpointOutput.lean) and [FisherArcOutput](GaussianEndpoint/FisherArcOutput.lean) use the square identity. [NormalizedWitness.noncommuting_trial](GaussianEndpoint/NormalizedPaths.lean) tests $G(1)$ against every positive power of $G(w)$. [NormalizedOutputTransfer](GaussianEndpoint/NormalizedOutputTransfer.lean) takes $\tau=s/d_{\mathrm F}(p,q)$ in the two-sample result for $\tau,2\tau$ with $0<\tau\le 1/2$. |
| Distance derivative, (3.2) | Compare $Q(t,0)$ with the limit of $Q(t,W)$ as $W\to\infty$. | [NormalizedDistance.trial_separation](GaussianEndpoint/NormalizedDistance.lean) compares numerator and denominator at $W=0,1$ by cross-multiplication. [Distance.exact_trials](GaussianEndpoint/Distance.lean) gives $49/928$ and $1/32$ at $(t,\varepsilon)=(8,0)$ after cancelling the common factor at $W=0$. |
| Open set, Section 3.3 | Whitening and a smooth local eigenbasis give endpoint coordinates. | [AffineChart](GaussianEndpoint/AffineChart.lean) proves that the derivative of an explicit chart is surjective. [AffineFisher](GaussianEndpoint/AffineFisher.lean) preserves lengths and minimizers. [FullEndpoint](GaussianEndpoint/FullEndpoint.lean) transports the [normalized exclusions](GaussianEndpoint/NormalizedGaussianOutputs.lean) to affine lines in the original entries. |
| Higher dimensions, Section 3.3 | Projection contracts Fisher speed and product extension preserves it. | The [matrix inequality](GaussianEndpoint/MarginalMetric.lean) bounds the padded marginal precision by the full precision. The [path](GaussianEndpoint/MarginalPaths.lean) and [distance](GaussianEndpoint/MarginalDistance.lean) results show that every minimizer between product endpoints projects with the same constant speed. [HigherEndpoint](GaussianEndpoint/HigherEndpoint.lean) applies this to the formula exclusions. |
| Scalar Gaussian, (3.3) | The trace of the scalar lift gives the distance, and projecting $G^\tau$ gives the path. | [ScalarGaussian](GaussianEndpoint/ScalarGaussian.lean) constructs the vertical exponential or orthogonal semicircle in the rescaled upper half-plane. It proves the same distance, constant speed and accumulated arc length directly. It does not identify the two path constructions or certify algebraicity at rational times. |

#### Section 4. Differential fields

| Result | Manuscript argument | Lean proof and scope |
| --- | --- | --- |
| Exact and logarithmic forms, Lemma 4.2 | Compare pole orders on a complete curve. | [NormLog](GaussianEndpoint/NormLog.lean) uses trace and norm to descend to a rational function field. [RationalLog](GaussianEndpoint/RationalLog.lean) proves that logarithmic derivatives there vanish at infinity. |
| Spectral curve, Lemma 4.3 | The nonzero linear coefficient of the spectral product forces both spectral arguments to be nonconstant. Two places have independent order vectors. | [SpectralField](GaussianEndpoint/SpectralField.lean) proves transcendence of the spectral roots. [SpectralExpansions](GaussianEndpoint/SpectralExpansions.lean) constructs the two Laurent expansions by successive quadratic extensions. [SpectralPolynomial](GaussianEndpoint/SpectralPolynomial.lean) separately proves that the quadratic has no root in $k(w)$. |
| Rank-one steps, Lemma 4.4 | Residues exclude a constant relation between the two horizontal forms on a finite cover. | [Residues](GaussianEndpoint/Residues.lean) tests the logarithmic differentials on the spectral field. [SpectralCover](GaussianEndpoint/SpectralCover.lean) transfers independence to algebraic extensions and rules out both primitives together. [Tower](GaussianEndpoint/Tower.lean) iterates the argument. |
| Strong normality, (4.2) | Embed the compositum in a universal differential field and compare coefficients over the constants. | [FieldCopies.StronglyNormalIn.copies](GaussianEndpoint/Kolchin.lean) uses [ConstantIntersection](GaussianEndpoint/ConstantIntersection.lean) to prove the inclusion for common differential overfields whose underlying fields are algebraically closed. This is the hypothesis of Proposition 4.5. |
| Descent, Proposition 4.5 | Use an independent differential copy and an ordinary copy inside a larger constant field. | Lean constructs [both copies](FieldCopies.md). [CopyDescent](GaussianEndpoint/CopyDescent.lean) and [StronglyNormal](GaussianEndpoint/StronglyNormal.lean) prove that $DL$ is algebraic over $k$ when $DL=Du/u$ on an algebraic cover of the step. |
| Linear systems, Section 4.2 | The ratio of two images of a fundamental matrix has constant entries. | [FieldCopies.Reach.linearSystem](GaussianEndpoint/FundamentalMatrix.lean) admits the field generated by the matrix entries directly. |
| Differential order, Proposition 4.6 | Differentiating stationarity gives the explicit system (4.5). | [SlopeField.slope_mem](GaussianEndpoint/SlopeField.lean) uses a derivation to show that $Dw\in A(L_Y)$, where $A$ is the relative algebraic closure of $k(w)$. [SlopeOrder](GaussianEndpoint/SlopeOrder.lean) proves closure under differentiation and the upper bound. [EndpointOrder](GaussianEndpoint/EndpointOrder.lean) uses the rank-one obstruction for the lower bound. |
| Inverse primitives, Section 4.4 | The system (4.6) forces $p'(T)$ to be rational in $p(T)$ over the coefficient field. The pole orders at infinity contradict this for $\deg p\ge 2$. | [InverseGerm](GaussianEndpoint/InverseGerm.lean) checks (4.6) for analytic branches. [InverseStep](GaussianEndpoint/InverseStep.lean) reduces to the same rational dependence. [InversePrimitive](GaussianEndpoint/InversePrimitive.lean) uses degrees of intermediate fields, which would force $\deg p$ to divide $\deg p-1$. |
| Mixed towers, Theorem 4.1 | Exclude the first step over which $w$ could become algebraic. | [MeromorphicGerm](GaussianEndpoint/MeromorphicGerm.lean) identifies the constant field as $\mathbb C$. [AdmissibleEndpoint](GaussianEndpoint/AdmissibleEndpoint.lean) inducts over all three types of step after adjoining algebraic endpoint coefficients. |

### Earlier results on the standardized family

[Manuscript.lean](GaussianEndpoint/Manuscript.lean) contains the earlier `bivariate_endpoint_no_go` theorem for `RankOneInverseTower`. Its steps have ordinary transcendence degree at most one or adjoin inverse primitives. The associated proofs are [InverseTower](GaussianEndpoint/InverseTower.lean), [InverseEndpoint](GaussianEndpoint/InverseEndpoint.lean), [InverseObservables](GaussianEndpoint/InverseObservables.lean), [EndpointDistance](GaussianEndpoint/EndpointDistance.lean) and [FiniteGaussianOutputs](GaussianEndpoint/FiniteGaussianOutputs.lean). For the full class in Definition 1.3, including strongly normal extensions, see [Domain.Tower](GaussianEndpoint/ManuscriptTower.lean) and the [statement index](#correspondence-with-the-manuscript) above.

## Interpretation and assumptions

The [field-copy argument](FieldCopies.md) uses the inclusion (4.2) in the form required by Proposition 4.5. To derive it from strong normality, Lean takes a universal field as a parameter with its embedding property for finitely differentially generated extensions of the fixed copy of $F$. The construction of universal differential fields lies outside the certificate. The direct linear-system argument has no universal-field premise.

The geometric statements start with the coordinate formula for the Gaussian Fisher metric and use $C^1$ curves, with distance defined by the infimum of their lengths. For a path evaluator, choose one minimizing path per endpoint pair. Each fraction or absolute length is tested wherever it is valid. The choice of path may depend arbitrarily on the endpoints. Applying them to a proposed endpoint expression requires its operations and branches to satisfy Definition 1.3 of the [manuscript](../paper/manuscript.pdf). The proof gives no obstruction for an unrestricted class of special functions.

## Earlier interval certificate

The separate `GaussianFisherCertificate` library proves that a different scalar energy for mean $(100,5)$ and covariance $\operatorname{diag}(s,10^{-4})$ has two distinct minimizers on the normalized interval $[0,1]$ for some $11<s<12$. LeanCert checks the dyadic interval bounds in kernel mode. Run `lake build GaussianFisherCertificate` for that proof or `lake build` for both libraries. [Earlier theorem](GaussianFisherCertificate.lean)
