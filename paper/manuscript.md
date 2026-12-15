---
title: "A differential-algebraic obstruction to endpoint formulas for Gaussian Fisher–Rao geodesics"
documentclass: article
fontsize: 11pt
indent: true
papersize: letter
geometry: "margin=1.05in"
bibliography: references.bib
biblio-style: plainnat
natbiboptions: "authoryear,round"
numbersections: true
colorlinks: true
linkcolor: black
citecolor: MidnightBlue
urlcolor: MidnightBlue
header-includes: |
  \usepackage{amsthm}
  \newtheorem{theorem}{Theorem}[section]
  \newtheorem{proposition}[theorem]{Proposition}
  \newtheorem{lemma}[theorem]{Lemma}
  \newtheorem{corollary}[theorem]{Corollary}
  \theoremstyle{definition}
  \newtheorem{definition}[theorem]{Definition}
  \theoremstyle{remark}
  \newtheorem{remark}[theorem]{Remark}
  \newtheorem*{plainremark}{Remark}
  \numberwithin{equation}{section}
  \renewcommand{\bibfont}{\small}
  \setlength{\bibsep}{2.5pt plus 1pt minus 0.5pt}
  \providecommand{\doi}[1]{\href{https://doi.org/#1}{\nolinkurl{#1}}}
abstract: |
  For two Gaussian distributions with the same mean, a matrix power gives the minimizing Fisher–Rao geodesic and a matrix logarithm gives its length. We show how the problem changes under a small displacement of one mean. On an open set of bivariate pairs, the minimizing geodesic is unique and has no conjugate points, yet neither its midpoint nor its length admits a local formula in a class that includes elementary functions, quadratures and solutions of finite linear differential systems. The proof reduces the endpoint problem to minimization over one real coordinate. Along a family parametrized by a single variance, the derivative of the distance determines this coordinate up to algebraic extension. We exclude the formulas by comparing two copies of a differential field and computing residues on an algebraic curve. The distance itself has algebraic differential order two along this family. Marginalization rules out formulas valid for all pairs in each dimension greater than one.
---

# Introduction

Given a Gaussian distribution $p$ and an initial velocity $v$, one can write down the Fisher–Rao geodesic $\tau\mapsto\operatorname{Exp}_p(\tau v)$ explicitly [@eriksen1987; @calvo1991]. To join $p$ to a prescribed endpoint $q$, one must still solve $\operatorname{Exp}_p(v)=q$. The least norm of a solution is the Fisher–Rao distance $d_{\mathrm F}(p,q)$. Can we compute that distance without first finding a minimizing velocity?

One can approach the problem numerically by shooting for the initial velocity [@lawson2023] or by approximating the distance directly [@nielsen2023]. For general multivariate Gaussians, no closed form for the distance is known [@cortes2026, Introduction].

For univariate Gaussians, the hyperbolic half-plane model gives elementary expressions for both the path and its length [@costa2015]. Another explicit case, valid in every dimension, arises when the means agree [@pinele2020]. By affine invariance of the Fisher metric [@skovgaard1984], we may then take $p=\mathcal N(0,I_d)$ and $q=\mathcal N(0,\Sigma)$. Then
$$
  \gamma_{p,q}(\tau)=\mathcal N(0,\Sigma^\tau),\qquad
  d_{\mathrm F}(p,q)=\frac{\|\log\Sigma\|_{\mathrm F}}{\sqrt{2}},
  \qquad 0\leq\tau\leq1,
$$
where $\|\cdot\|_{\mathrm F}$ denotes the Frobenius norm.

We start with such a pair in dimension two and displace the target mean slightly in both eigendirections of its covariance matrix. This gives the family
\begin{equation}\label{eq:family}
 p=\mathcal N(0,I_2),\qquad
 q_t=\mathcal N\!\left((\varepsilon,\varepsilon)^\top,
                \operatorname{diag}(t,2)\right),
 \qquad t\text{ near }8,
\end{equation}
with $\varepsilon>0$ fixed and sufficiently small. Here $t$ is the first target variance, while $\tau$ denotes time along a single geodesic.

To understand the effect of this displacement, we use the matrix representation of @kobayashi2023 [Theorems A and B]. In this representation, the positive-definite matrices that project to a given Gaussian form its *fiber*. We take the identity matrix as the representative of $p$ and seek the matrix $G$ in the fiber of $q_t$ nearest to the identity. Projecting $G^\tau$ then gives a shortest path from $p$ to $q_t$.

In dimension two a single real coordinate $w$ parametrizes the fiber. When the means agree, the minimum occurs at $w=0$. For the perturbed family \eqref{eq:family}, the minimizing coordinate $w(t)$ varies with $t$. Although the distance $f(t)=d_{\mathrm F}(p,q_t)$ records only the minimum value, its derivative determines the location of the minimum up to finitely many choices. More precisely, $w$ is algebraic over $\mathbb C(t,f')$. Thus a formula for the distance would, upon differentiation, give a polynomial equation for the coordinate that determines the whole path.

The midpoint also determines $w$ up to algebraic extension. We use these two observations to rule out local formulas for the distance and the midpoint on an open set of pairs. Write $\mathcal N_d$ for the manifold of normal distributions on $\mathbb R^d$ with positive-definite covariance. We call an endpoint formula *admissible* if, on restriction to affine lines, its values can be obtained locally from finite towers of differential fields in the sense of Definition \ref{def:admissible}. This permits algebraic functions, exponentials, logarithms, quadratures and solutions of finite linear differential systems.

\begin{theorem}[Local obstruction to Gaussian endpoint formulas]\label{thm:main}
There exists a nonempty open set $U\subset\mathcal N_2\times\mathcal N_2$ such that each $(p,q)\in U$ is joined by a unique constant-speed minimizing Fisher--Rao geodesic $\gamma_{p,q}\colon[0,1]\to\mathcal N_2$. Neither of the maps
\[
  (p,q)\longmapsto\gamma_{p,q}(1/2),
  \qquad
  (p,q)\longmapsto d_{\mathrm F}(p,q)
\]
has an admissible formula on any nonempty open subset of $U$.
\end{theorem}

\begin{plainremark}[Regularity of the minimizing geodesic]
For $d\geq2$ the sectional curvatures at each Gaussian fill the interval $[-1,2/7]$. The upper bound excludes conjugate points on any geodesic segment of length less than $\pi\sqrt{7/2}$ \citep[Theorem~B and Corollary~3.8(iii)]{cortes2026}. At $t=8$ in \eqref{eq:family}, the equal-mean formula gives
\[
  \lim_{\varepsilon\downarrow0}d_{\mathrm F}(p,q_8)
  =\sqrt{\frac{\log^2 8+\log^2 2}{2}}
  =\sqrt{5}\log 2 \approx 1.55
  <\pi\sqrt{7/2}\approx 5.88 .
\]
By continuity, for sufficiently small $\varepsilon>0$ we can choose $U$ around $(p,q_8)$ so that every distance in $U$ lies below the bound. Uniqueness follows independently from the minimization in Lemma~\ref{lem:minimizer} and Section~\ref{sec:domains}. In the local frame used there, $w$ depends analytically on both endpoints.
\end{plainremark}

The midpoint assertion concerns the five coordinates of the distribution taken together. A formula for the point at an arbitrary fraction of the path would give all five at $\tau=1/2$. Restricting the domain to a dense open set of bivariate pairs cannot avoid the obstruction, since every such set meets $U$ in a nonempty open set.

For a path parametrized by arc length, the argument is less immediate. The arc length at the midpoint is $d_{\mathrm F}(p,q)/2$, which is itself unknown. Proposition \ref{prop:absolute} shows how to recover $w$ up to algebraic extension from two observations at fixed lengths $s$ and $2s$.

To pass to higher dimensions, we adjoin independent standard normal coordinates to both endpoints. Projecting any minimizing path for the enlarged pair onto the first two coordinates gives a minimizing path for the original pair.

\begin{corollary}[Formulas valid for all endpoint pairs]\label{cor:all-pairs}
For each fixed $d\geq 2$, neither the Fisher--Rao distance nor a choice of minimizing midpoint has an admissible formula valid on all of $\mathcal N_d\times\mathcal N_d$. The same conclusion holds for evaluating a minimizing geodesic at an arbitrary prescribed fraction of its length or at an arbitrary prescribed arc length from the source.
\end{corollary}

For the distance along \eqref{eq:family}, we can also determine the least order of an algebraic differential equation. A nonzero polynomial over $\mathbb C(t)$ relates $f,f',f''$, but none relates $f,f'$ alone (Corollary \ref{cor:distance-order}). Here the derivatives are taken with respect to the endpoint variance $t$.

## The class of endpoint formulas

A formula valid near $(p,q_8)$ must also work as $t$ varies in \eqref{eq:family}. Along any such affine line, the field of rational expressions in the endpoint coordinates is $\mathbb C(t)$. We specify which operations a formula may use by describing how it may enlarge this field.

To allow local choices of roots and logarithms, we work with germs of meromorphic functions. Two functions represent the same germ at a point if they agree on a neighborhood of that point. A differential field of germs is closed under $D=d/dt$.

\begin{definition}\label{def:admissible}
An admissible tower is a finite chain of differential fields of meromorphic germs at a common point, starting at $\mathbb C(t)$, with constant field $\mathbb C$ throughout. Each step $k\subseteq F$ is of one of the following types.
\begin{enumerate}
\item The ordinary transcendence degree of $F/k$ is at most one.
\item $F/k$ is a strongly normal extension in the sense of Kolchin.
\item $F$ is generated as a differential field over $k$ by a local inverse value $T=\phi^{-1}(g)$, where $g\in k$ and $\phi'(z)=\exp(-P(z))$ for a fixed polynomial $P\in\mathbb C[z]$.
\end{enumerate}
An endpoint formula is admissible if it satisfies the following condition on every nonconstant affine line segment of endpoint pairs in its domain. Each open subinterval contains a nonempty open subinterval on which, locally, every scalar output is a pointwise choice from a finite list of regular branches belonging to admissible towers. For a path evaluator, impose this condition after fixing any fraction or absolute length valid throughout the segment. The derivative in every step is the total derivative along that line.
\end{definition}

A regular branch is analytic at the point in question. The formula may select a different branch for each coordinate, and the branches may be complex provided the selected values give the required real output. The condition applies even to lines on which a particular expression becomes singular. This matters in higher dimensions, where the proof tests a formula on pairs with independent standard normal coordinates in common.

Towers of the first type suffice for elementary functions and quadratures. They also allow regular solutions of first-order algebraic differential equations over $k$. For any such solution $y$, the derivative $Dy$ is algebraic over $k(y)$. Differentiating its separable minimal polynomial shows that all higher derivatives belong to $k(y,Dy)$. For example, a regular branch of the Lambert function satisfies $D(W(g))=(Dg/g)W(g)/(1+W(g))$ wherever the quotient is defined.

A finite linear system may introduce several algebraically independent functions at once. The second type covers such systems through the Picard–Vessiot extension generated by a fundamental matrix [@vanderput2003].

The third type admits certain inverse functions, including the inverse error function up to constant rescaling. Differentiating $\phi(T)=g$ gives $DT=(Dg)e^{P(T)}$, so even a single inverse can lead to a coupled system for $T$ and $e^{P(T)}$. In all three cases the derivative is taken along the endpoint line. If a parameter of a special function varies along that line, a differential equation in its argument alone need not establish admissibility.

## Idea of the proof

Let $E(t,w)$ be twice the squared matrix distance from the identity to the representative of $q_t$ with coordinate $w$. At the minimum,
$$
  2f(t)^2=E(t,w(t)),\qquad
  4f(t)f'(t)=\partial_t E(t,w(t)).
$$
When we differentiate the first identity, the term containing $w'(t)$ drops out because $\partial_w E=0$.

Section \ref{sec:bivariate} expresses $E$ as twice the sum of the squares of two logarithms $\log X$ and $\log Y$, with $X,Y$ algebraic in $t,w$. Their partial derivatives are algebraic, so $\partial_t E$ is linear in the logarithms. The quotient $(\partial_t E)^2/E=8(f')^2$ therefore depends on the logarithms only through their ratio. At the minimum, stationarity makes this ratio algebraic in $t,w$. Section \ref{sec:observables} shows that the resulting expression still depends on $w$, which gives the desired polynomial relation. For the midpoint, squaring a lift gives a more direct route to $w$.

The same logarithms enter the proof that $w$ itself has no admissible formula. Denote their values at $w(t)$ by $L_X,L_Y$ and put $R=L_X/L_Y$. Differentiating $L_X=R L_Y$ recovers both logarithms from $w$ and $Dw$ up to algebraic extension. Conversely, their ratio determines $w$ algebraically.

Section \ref{sec:algebra} considers the first step in a proposed tower at which $w$ could become algebraic. A step of transcendence degree one would force a nontrivial constant linear combination of $dX/X$ and $dY/Y$ to be exact. Its residues would vanish, but the residues at two points of the spectral curve force both coefficients to be zero.

A strongly normal extension can have much larger transcendence degree. By comparing two copies of the extension, we show that $DL_X$ and $DL_Y$ would already be algebraic over the preceding field. Two successive integrations would then recover the logarithms, bringing us back to the first case. The differential equation for $w$ gives a separate test for the inverse functions.

Appendix \ref{sec:nielsen} examines a proposed matrix construction [@nielsen2023pmlr; @nielsen2024] whose projected midpoint can lie off the minimizing arc. Appendix \ref{sec:verification} describes the scope of the Lean proofs.

\input{bivariate-family}
\input{endpoint-observables}
\input{differential-algebra}

# Discussion

A formula for the distance would also tell us how the length of a minimizing geodesic changes as we vary an endpoint. On the family \eqref{eq:family}, the derivative with respect to one variance determines the minimizing coordinate up to finitely many choices, by \eqref{eq:distance-envelope}. This is why the obstruction persists even if we ask only for the distance.

The minimizing coordinate moves very little as the means separate. At $t=8$, the proof of Lemma \ref{lem:minimizer} gives $0<w(8)<3\varepsilon^2/10$ for sufficiently small $\varepsilon>0$. Throughout this perturbation the minimizing geodesic remains unique and free of conjugate points.

The decisive change occurs in the spectrum. At $\varepsilon=0$ the roots in \eqref{eq:spectral-roots} are
$$
 x=\frac{2t+1+w^2}{\sqrt{2t}},\qquad y=\frac{t+2}{\sqrt{2t}}.
$$
Since $y$ is constant along the fiber, $Y$ contributes no zeros or poles. Displacing the mean in both eigendirections introduces the term $\varepsilon^2(1/t-1/2)w$ in $xy$. However small its coefficient, this term forces both roots to vary with $w$. The zeros and poles of $X$ and $Y$ then give two independent residue conditions (Lemma \ref{lem:spectral-valuations}).

The distance and the minimizing coordinate both have algebraic differential order two. Order alone cannot explain the obstruction. The elementary function $e^t+e^{\sqrt{2}t}$ also has order two over $\mathbb C(t)$. Its value and derivative recover both exponentials, which are algebraically independent since distinct monomials have distinct exponential rates.

Equation \eqref{eq:gauge-system} tells us how to continue the minimizing branch locally. Finding initial data that select this branch remains part of the endpoint problem. The obstruction gives no lower bound on the cost of approximation and leaves room for exact formulas outside Definition \ref{def:admissible}.

The argument leaves open uniqueness for arbitrary pairs and the existence of formulas at other fixed fractions of the path. In higher dimensions, the product pairs used in Corollary \ref{cor:all-pairs} have empty interior. A local formula could therefore avoid them altogether. Does the obstruction persist on an open set when the added coordinates may also correlate with the original two?

\appendix
\input{midpoint-counterexample}
\input{verification}
