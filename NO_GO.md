# A no-go theorem for bivariate Gaussian Fisher–Rao endpoint formulas

## Statement and scope

The [mathematical background](MATH.md) describes the Fisher metric, the explicit exponential map, and the horizontal lift used below.

The [Lean certificate](formalization/README.md) covers all three kinds of step below, with independent finite choices of branches, on the bivariate open set. It also proves the elementary univariate result and the obstruction along product families in every higher dimension. The [field-copy proof](formalization/FieldCopies.md) derives the embedding property from the universal-field formulation of strong normality and treats fundamental matrices directly.

Let the input be two Gaussians, and let the output be a minimizing Fisher–Rao midpoint, a point on a minimizing geodesic at fractional or absolute arc length, or the Fisher distance. Start with rational functions of the inputs and arbitrary complex constants. On a one-parameter slice, restrict branches to meromorphic germs and take the endpoint parameter as the differential variable. The following finite operations may be mixed in any order.

- Algebraic functions, exponentials, logarithms, and finite piecewise selection.
- Differential-field adjunctions of ordinary transcendence degree at most one. These include primitives and solutions of scalar first-order algebraic differential equations over the field already constructed.
- Ordinary strongly normal differential extensions with the same algebraically closed constant field. This includes Picard–Vessiot extensions, which can adjoin a fundamental solution matrix for any finite linear differential system over the field already constructed.
- Local analytic inverses of fixed primitives with derivative $e^{-p(z)}$ for polynomial $p$. This includes inverse error function evaluations.

In dimension two, the obstruction holds on an open set of endpoints. In each fixed dimension greater than two, it rules out a formula that covers every pair of endpoints. The scalar problem has an elementary solution. On the witness slice the minimizing gauge and the Fisher distance both have algebraic differential order exactly two. The theorem concerns the explicit classes above.

## The witness slice and its spectral functions

Write the source as the standard bivariate Gaussian. Fix a sufficiently small positive constant $\epsilon$, and give the target mean $(\epsilon,\epsilon)$ and covariance $\operatorname{diag}(t,2)$, where $t$ varies on a real interval about $8$.

The horizontal lift uses symmetric positive-definite matrices

$$
 G(w)=L\operatorname{diag}(a^{-1},b^{-1},1,a,b)L^\top,\qquad
 L=\begin{pmatrix}I&0&0\\ \mu^\top&1&0\\ wJ_2-\mu\mu^\top/2&-\mu&I\end{pmatrix},
$$

where $(a,b)=(t,2)$, $\mu=(u,v)=(\epsilon,\epsilon)$, and $J_2=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. The block exchange matrix sends $G(w)$ to its inverse by conjugation. Its spectrum is $1,e^{\pm A},e^{\pm B}$ with $A\ge B\ge0$. Set

$$
\begin{aligned}
 S&=\frac{(a+1)(b+1)+(b+1)u^2/2+(a+1)v^2/2+w^2}{\sqrt{ab}},\\
 P&=a+b+u^2+v^2
 +\frac{(1+u^2/2)^2+(w+uv/2)^2}{a}
 +\frac{(1+v^2/2)^2+(w-uv/2)^2}{b}.
\end{aligned}
$$

Then $P=\operatorname{tr} G-1$ and $S^2=e_2(G)+\operatorname{tr}G+1$, where $e_2(G)$ is the sum of the principal $2\times2$ minors. The two roots $x\ge y\ge 2$ of $z^2-Sz+P$ are $2\cosh[(A+B)/2]$ and $2\cosh[(A-B)/2]$, respectively. Define

$$
 X=(x+\sqrt{x^2-4})/2,\quad Y=(y+\sqrt{y^2-4})/2,\quad L_X=\log X,\quad L_Y=\log Y.
$$

The energy is $E=\tfrac12\|\log G\|_F^2=2(L_X^2+L_Y^2)$.

Let $s_2=1/\sqrt{ab}$, $p_2=1/a+1/b$, and $p_1=uv(1/a-1/b)$. Thus $S=S_0+s_2 w^2$ and $P=P_0+p_1w+p_2w^2$, where $S_0$ and $P_0$ are the values at $w=0$. Put $c=-p_1/(2p_2)$. For $f(r)=\operatorname{acosh}(r/2)^2$, $f'(r)$ decreases and $rf'(r)$ increases strictly for $r\ge2$. Indeed, at $r=2\cosh h$ they are $h/\sinh h$ and $2h\coth h$. Consequently $E_S=2(xf'(x)-yf'(y))/(x-y)>0$ and $E_P=2(f'(y)-f'(x))/(x-y)>0$, with their divided-difference limits at equal roots. The function $f$ is analytic at $2$, and the symmetric sum $f(x)+f(y)$ extends at collisions. Every stationary point for the witness family lies in $0<w<c$, since $E_w=E_S S_w+E_P P_w$. The energy is coercive because $P$ diverges as $|w|$ increases. At $\epsilon=0$ the unique minimum is $w=0$, with positive $E_{ww}$ and distinct $x,y>2$ at $t=8$. The analytic implicit function theorem and the shrinking interval $0<w<c=O(\epsilon^2)$ give a unique globally minimizing analytic gauge $w(t)$, with positive Hessian, for small fixed $\epsilon>0$ and $t$ near $8$.

Denote $\ell_X=\log X,\ \ell_Y=\log Y$ as functions of the independent variables $t,w$ on the chosen branches. The stationarity equation is

$$
 \ell_X=R\ell_Y,\qquad
 R=-\frac{\partial_w\ell_Y}{\partial_w\ell_X}.
$$

Here $\partial_w\ell_X>0$ and $\partial_w\ell_Y<0$, as $S_w>0$ and $P_w<0$ in the confinement interval. At $\epsilon=0$ the log ratio on the zero-gauge solution is $(\log t+\log 2)/(\log t-\log 2)$, with nonzero derivative at $8$. Hence for small fixed $\epsilon>0$, the analytic ratio $R$ on the minimizing branch has $DR\ne0$ throughout a smaller interval. The notation $D=d/dt$ means total differentiation along this branch. It follows that

$$
 L_Y=\frac{DX/X-R\,DY/Y}{DR},\qquad L_X=R L_Y. \tag{1}
$$

All quantities $X,Y,R$ are algebraic over the field generated by $t,w$. Also $w$ is algebraic over the field of $t,X,Y$, by the expression for $S$.

We will also use algebraic recovery from $R$. As a function of formal $w$, $R^2+R^{-2}$ is rational over the field generated by $t,\sqrt{2t}$. Indeed,

$$
 R^2=\frac{(P_w-S_w y)^2(x^2-4)}{(S_w x-P_w)^2(y^2-4)},
$$

and interchanging $x,y$ reciprocates the expression. At $w=0$ this sum is finite, as $P_w\ne0$ and $x,y>2$. At infinity, the roots have Laurent expansions

$$
 x=s_2 w^2+O(1),\qquad y=p_2/s_2+(p_1/s_2)w^{-1}+O(w^{-2}).
$$

They follow from the simple finite root of $w^{-2}z^2-(s_2+S_0w^{-2})z+p_2+p_1w^{-1}+P_0w^{-2}$ at $w^{-1}=0$. There $R=O(1/w)$ on the branch with $x$ large. Thus the sum is nonconstant in formal $w$. If $w$ is transcendental over a field $k$ containing the endpoint parameter and $\sqrt{2t}$, clearing denominators gives $w$ algebraic over $k(R)$. One can adjoin $\sqrt{2t}$ at the base throughout. These statements are independent of which algebraic spectral branches are used at infinity.

## Two logarithms in a differential tower

Work in a common differential overfield of the actual analytic germs and the proposed tower, with algebraically closed constant field $\mathbb C$. Finite algebraic extensions preserve this constant field. For a differential field pair $k\subset K$, let $d_r$ be the relative Kähler differential and let $\nabla_D(d_r z)=d_r Dz$ with the semilinear rule for coefficients. This is well defined since $D(k)\subseteq k$. If $DL=DX/X$, the relative form

$$
 \omega=d_r L-d_r X/X
$$

satisfies $\nabla_D\omega=0$. Horizontal forms that are linearly independent over the constants are independent over $K$ because differentiating a shortest normalized relation forces its coefficients to be constants.

We use the following residue facts. In an algebraic function field of one variable, $df$ has residue zero and $du/u$ has residue $\operatorname{ord}(u)$. A nonconstant function on its complete smooth curve has a zero or pole. For a finitely generated extension of arbitrary transcendence degree over algebraically closed $k$, an exact form $df$ in the span over $k$ of finitely many logarithmic forms must vanish. If $f\notin k$, make the other elements of a transcendence basis beginning with $f$ constant and pass to a one-variable function field. At a pole of $f$, $df$ has pole order at least two and logarithmic forms have at most simple poles. This also proves $v,u\in k$ whenever $d_r v=d_r u/u$.

At the first tower stage over which $w$ becomes algebraic, let $k$ be the preceding field, so $w$ is transcendental over $k$. Enlarge the next field algebraically to contain $w,X,Y,R$. Formula (1) then puts $L_X,L_Y$ in that differential field $K$. The two forms $\omega_X,\omega_Y$ above are horizontal. Neither spectral argument is algebraic over $k$. If a root $z=X+1/X$ or $Y+1/Y$ were algebraic over $k$, the spectral polynomial would give a nonzero polynomial in $w$ over an algebraic extension of $k$, since its coefficient at $w$ is $p_1\ne0$.

At a place over $w=\infty$, the displayed expansions show that exactly one of $x,y$ has a pole, and the other has a nonzero finite limit. For the corresponding $X,Y$, exactly one has nonzero valuation. A second place with nonzero valuation of the other exists by nonconstancy. Thus the two column vectors of valuations are independent. These calculations can take place on a finite algebraic extension of $k(w)$ containing the spectra, passing to algebraically closed relative coefficients for the complete curve. Places extend and multiply the corresponding orders by a ramification index.

If the stage has transcendence degree one, the two horizontal forms must be constant-proportional. This is impossible by the two valuation tests, since their residues are the negatives of the valuations of $X,Y$. One may take residues in a finite subfield over $k(w)$ containing all quantities in the relative identity. If instead $w$ was already algebraic over $\mathbb C(t)$, (1) makes both logs algebraic. Their logarithmic derivative equalities with respect to $t$ imply the relative differential equalities on a curve over $\mathbb C$, because $Dt=1$. Residues force both spectral arguments to be constant, contrary to $DR\ne0$. This proves the obstruction for finite sequences of transcendence-degree-one steps, including genuinely nonlinear first-order equations.

## Strongly normal steps

Section 4 of the [manuscript](paper/manuscript.pdf) uses [two field copies](formalization/FieldCopies.md) to reduce a strongly normal step to two primitive adjunctions. For comparison, the argument below uses the torsor representation.

Let $F/k$ be an ordinary strongly normal extension at the first stage in the argument. Enlarge $k$ to its algebraic closure in a common algebraically closed differential overfield and replace $F$ by the compositum. This preserves the constant field, strong normality, and transcendence of $w$ over $k$. For strong normality, an embedding over the enlarged base fixes the original base, agrees on the algebraic base extension, and preserves the original extension up to constants as in the definition. The algebraic trivialization of a torsor can alternatively be included as a finite base step. See the [strongly normal torsor characterization](https://cahierstgdc.com/wp-content/uploads/2020/10/BLAZQUEZ-SANZ-al-LXI-4.pdf#page=20) and the [Picard–Vessiot torsor theorem](https://www2.math.upenn.edu/~harbater/DiffEmb.pdf#page=13).

Under that characterization, $F=k(G)$ for a connected algebraic group $G$ over $\mathbb C$, with differential automorphisms given by right translations by $G(\mathbb C)$. The derivation on $k(G)$ is the coefficient derivation plus a right-invariant vector field, since their difference commutes with these Zariski dense translations. The coefficient derivation preserves the left-invariant forms defined over the constants, and the right-invariant vector field has zero Lie derivative on them. Hence the left-invariant forms give a horizontal basis for the relative differentials on $F/k$ and on every finite algebraic extension $K/F$. Every horizontal form in $K$ has constant coefficients in this basis and descends to $F$.

For each of the two pairs $DL=DX/X$, the associated $\omega$ is therefore a left-invariant form in $F$. If $n=[K:F]$, trace and norm give

$$
 n\omega=d_r\operatorname{Tr}_{K/F} L-d_r\log \operatorname{Norm}_{K/F} X.
$$

Subtracting from $n\omega=d_r(nL)-n\,d_rX/X$ gives an exact/logarithmic equality. The residue fact yields $L\in F$ and $X^n\in F$. Use the same argument for $Y,L_Y$. Now apply each left translation on $G$ to that identity and subtract the unshifted identity. Exact/logarithmic rigidity makes $d_r L_X,d_r L_Y,d_r\log X^n,d_r\log Y^n$ individually left invariant. In this expression the logarithmic differentials mean $d_r X^n/X^n$ and need no actual logarithm inside $F$.

Inside the $k$-vector space of left-invariant forms on $G_k$, the span of $d_r L_X,d_r L_Y$ has zero intersection with the span of $d_r\log X^n,d_r\log Y^n$. This is the exact/logarithmic pole fact applied to linear combinations with coefficients in $k$. The intersection remains zero over $K$, since the left-invariant forms give a basis of all relative differentials. However, $w$ is algebraic over $k(L_X,L_Y)$ via $R$, and also over $k(X^n,Y^n)$. Therefore its relative differential lies in both extended spans. It vanishes, forcing $w$ algebraic over $k$, a contradiction.

This covers any finite mixture of the ordinary strongly normal steps and the one-variable steps, without requiring the gauge to satisfy a linear equation.


## Exact differential order and inverse exponential-integrand steps

Write $F=\ell_X-R\ell_Y$, $L=L_Y$, and $A_i=\partial_i\ell_X-R\partial_i\ell_Y$ for $i=t,w$. Since $E_w=4(\partial_w\ell_X)F$ and the Hessian is positive, $A_w-R_wL=\partial_w F\ne0$. Thus

$$
 Dw=\frac{R_tL-A_t}{A_w-R_wL},\qquad DL=\partial_t\ell_Y+(\partial_w\ell_Y)Dw. \tag{2}
$$

All coefficients are algebraic over $\mathbb C(t,w)$. The two partial derivations extend through the finite algebraic spectral field, and $D=\partial_t+(Dw)\partial_w$ on the germ. Thus (2) makes the field of the spectral data and $L$ differential with transcendence degree at most two. The quantities $w,Dw,D^2w$ are dependent. If $w,Dw$ were dependent, differentiating the square-free minimal relation for $Dw$ would give a differential field algebraic over $\mathbb C(t,w)$, excluded by the one-variable argument. The order is exactly two.

The [distance has the same order](formalization/GaussianEndpoint/DistanceOrder.lean). For $f(t)=d_{\mathrm F}(p,q_t)$, the identity $f^2=(1+R^2)L^2$ places $f$ and all its derivatives in an algebraic extension of this differential field. Conversely, $w$ is algebraic over $\mathbb C(t,Df)$ by the distance calculation below. A differential field of transcendence degree at most one containing $f$ would therefore contradict the one-variable obstruction.

Consider $T=\phi^{-1}(g)$ for a fixed function with $\phi'(z)=e^{-p(z)}$ and a polynomial $p$ of degree $d\ge2$. This includes inverse erf after a constant rescaling. Put $H=e^{p(T)}$, $b_0=Dg\ne0$. Then $DT=b_0H,\ DH/H=b_0Hp'(T)$, so $k(T,H)$ is differential with transcendence degree at most two. Constant inputs add constants. Suppose this stage first makes $w$ algebraic, and enlarge it finitely to $K$ as before. In degree two, $L$ is transcendental over $k(w)$. An algebraic $L$ would make (2) a one-variable differential extension over $k$ containing $w$, which the one-variable argument rules out.

The two horizontal forms are independent over the constants. Project to ordinary relative differentials over $k(L)$, where $w$ is still transcendental and the two valuation tests apply. Horizontality makes the forms a $K$-basis. Write $d_r p(T)-d_rH/H=\alpha\omega_X+\beta\omega_Y$ with constant coefficients. Project next to ordinary relative differentials over $k(w,X,Y,R)$. These projections are used only for residues. The identity becomes $d_r[p(T)-(\alpha R+\beta)L]=d_rH/H$. The residue fact gives $H$ and $v=p(T)-(\alpha R+\beta)L$ in $A=\overline{k(w)}$. If $\alpha R+\beta=0$, the nonconstant $R$ gives $\alpha=\beta=0$ and the original equality over $k$ would force $T,H$ algebraic over $k$. Otherwise $A(L)=A(p(T))$. By (2) and algebraic differentiation $D(A)\subseteq A(L)$. Thus $p'(T)=DH/(b_0H^2)\in A(p(T))$. At $T=\infty$, $p'(T)$ has pole order $d-1$, while every rational function of $p(T)$ has order divisible by $d$. This excludes the step.


## Geometric transfers and the scalar result

At the identity a horizontal tangent lift for mean velocity $h$ and covariance velocity $B$ has blocks

$$
 V=\begin{pmatrix}-B&h&0\\h^\top&0&-h^\top\\0&-h&B\end{pmatrix}.
$$

Its Fisher norm squared is $\operatorname{tr}(V^2)/4=\|h\|^2+\operatorname{tr}(B^2)/2$. The normalization extends by the affine action and its congruence action on the lift. Block Cholesky parametrizes the entire endpoint fiber by the skew block $wJ_2$. Projection decreases length, and a minimizing Gaussian geodesic lifts horizontally through $I$ by the [Riemannian submersion](https://arxiv.org/abs/2304.12575). Thus $d_F^2=\min_w E(w)/2$, and energy minimizers project to minimizing geodesics. On the witness slice the unique minimizing lift is $G(w)^\tau$ at fraction $\tau$ of its Fisher arc length.

**Midpoint.** Let the midpoint have precision $\Theta_m$, mean $\mu_m$, and $\delta_m=\Theta_m\mu_m$. The actual lifted midpoint $H=G_m(\eta)$ obeys $H^2=G(w)$. Put $W_m=\eta J_2-\mu_m\mu_m^\top/2$. The upper-left block of $H^2$ is

$$
 \Theta_m^2+\delta_m\delta_m^\top+\Theta_m W_m^\top W_m\Theta_m.
$$

Matching a diagonal entry with the endpoint precision gives a quadratic in $\eta$ with positive leading coefficient $(\Theta_m^2)_{ii}$. Its actual root is algebraic over the midpoint and the endpoint. Then the skew block of $H^2$ recovers $w$ algebraically. A fractional-arc-length path gives the midpoint by specialization to $\tau=1/2$.

**Absolute arc length.** Choose a fixed small positive $s$ with $2s<d_F$ throughout a smaller witness interval. Evaluate the proposed formula at $s,2s$ and use the midpoint quadratic to recover the actual lift $H$ at $s$. The endpoint lift $G(w)$ commutes with $H$, so the entries of $[H,G(W)]$ vanish at $W=w$. At $\epsilon=0,t=8$, $H$ is a diagonal positive power of a diagonal matrix with five distinct eigenvalues. The coefficient $G'_W(0)$ has a nonzero off-diagonal, so $[H,G'_W(0)]\ne0$. This persists in the local witness family by continuity. At least one commutator entry is therefore a nonzero polynomial in $W$, making the endpoint gauge algebraic over the proposed path values.

**Distance.** Put $E_*=E(t,w(t))=2d_F^2$. By stationarity, differentiation gives

$$
 8(Dd_F)^2=\frac{(DE_*)^2}{E_*}
 =Q(t,w)=8\,\frac{(R\,\partial_t\ell_X+\partial_t\ell_Y)^2}{1+R^2}. \tag{3}
$$

The right-hand side is algebraic in $t,w$ and nonconstant in formal $w$. As $w\to+\infty$ on the branch with $x$ large, $R\to0$ and $\partial_t\ell_Y\to1/(2t)$, giving $2/t^2$. At $w=0,\ \epsilon>0$, $R=\sqrt{x^2-4}/\sqrt{y^2-4}$. As $\epsilon\to0$ this tends to a positive value $R_0$ and both partial log derivatives tend to $1/(2t)$. This gives $(2/t^2)(R_0+1)^2/(1+R_0^2)>2/t^2$, with separation persisting for small positive $\epsilon$. The expression is invariant under the spectral root swap and either log sign change, as seen by writing it as $8(\ell_{X,w}\ell_{Y,t}-\ell_{Y,w}\ell_{X,t})^2/(\ell_{X,w}^2+\ell_{Y,w}^2)$. Hence $w$ is algebraic over $\mathbb C(t,Dd_F)$. A distance formula in an allowed differential tower would give $w$ in that tower after algebraic adjunction.

**Dimensions and generic bivariate endpoints.** The proof persists for fixed $b$ near $2$, small fixed $u,v>0$, and $t$ near $8$. The confinement and strict derivative inequalities persist in these parameters by the implicit function theorem. The proof of nonconstancy in (3) also persists by continuity with zero mean. Varying the source and the covariance eigenbasis by affine isometries makes these witness slices fill an open set of bivariate endpoints, so a formula on a dense open bivariate domain would have to work on one of the slices. For a formula covering all endpoint pairs in fixed dimension $d>2$, append independent standard normal coordinates to both bivariate endpoints. The product embedding preserves Fisher lengths. Marginalization contracts Fisher speed because the marginal score is the conditional expectation of the full score. Comparing the two maps makes the endpoint distances equal, and every minimizing full path projects to a minimizing bivariate path at the same speed. Thus a universal higher-dimensional formula would give one in dimension two.

**Scalar case.** In dimension one there is no skew gauge and no pair of independent spectral logarithms. With normalized variance $r$ and mean $m$, the scalar lift has reciprocal eigenvalues $e^A,e^{-A}$ and eigenvalue $1$. Its trace satisfies $(\operatorname{tr}G+1)/4=(1+r+m^2/2)^2/(4r)=\cosh^2(A/2)$. For standard deviations $\sigma_p,\sigma_q$ the arc length is

$$
 \sqrt2\,\operatorname{acosh}\!\left(1+
 \frac{(\mu_q-\mu_p)^2+2(\sigma_q-\sigma_p)^2}{4\sigma_p\sigma_q}
 \right).
$$

The full path is the projection of $G^\tau$, expressible with fixed-size algebraic spectral operations, exp, and log. Its cumulative arc length is $\tau d_F$.

## Gate examples and boundary

Nested Lambert $W$ and fixed-modulus elliptic calls are scalar first-order algebraic ODE steps. For $T=W(g)$, $DT=(Dg/g)T/(1+T)$. For $T=\wp(g)$ with fixed invariants, $(DT)^2=(Dg)^2(4T^3-g_2T-g_3)$. A Picard–Vessiot step allows a linear system of any finite rank, including an inhomogeneous system after homogeneous augmentation. Fixed-parameter Airy, Bessel, and hypergeometric functions satisfy such equations after composition with an earlier regular argument. A varying special-function parameter requires checking the associated differential extension. The defining differential relation must survive restriction to the endpoint slice as a nonzero relation in the total derivative. Finite algebraic selections and comparisons reduce to a choice of local analytic branch on a smaller interval. Formula closure across two fixed evaluations is obtained by concatenating their towers, using base change with the same constants.

A nonlinear second-order solution gate lies beyond the asserted scope. In fact (2) gives a coupled first-order system for the local gauge and one spectral logarithm, and eliminating the logarithm yields an algebraic second-order equation. This sets the boundary of the stated operation class.

## Verification

The analytic proof establishes the obstruction. The [verification script](experiments/verify_endpoint_no_go.py)
checks the spectral, midpoint, scalar, and distance-envelope identities with SymPy. It also evaluates the
envelope at numerical stationary gauges on the bivariate test family. The [scalar tests](tests/test_scalar_case.py)
check the univariate geometry and projected paths.

Run from the repository root in a development environment with SymPy installed.

~~~sh
python -m pip install -e ".[dev]" sympy
python -m experiments.verify_endpoint_no_go
pytest -p no:capture tests/test_scalar_case.py
~~~
