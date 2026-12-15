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
  We exhibit an open set of bivariate Gaussian pairs whose minimizing Fisher–Rao geodesic is unique and free of conjugate points. Neither the midpoint nor the distance admits a local formula in a class that includes elementary functions, quadratures and solutions of finite linear differential systems. The proof reduces the endpoint problem to minimization over one real coordinate. The derivative of the distance with respect to one target variance determines this coordinate up to algebraic extension. Residues on an algebraic curve and a comparison of two copies of a differential field rule out the permitted formulas. On the resulting one-parameter family, the distance satisfies an algebraic differential equation of order two and none of lower order. Marginalization excludes formulas valid for all pairs in each dimension greater than one.
---

# Introduction

How much of a shortest Fisher–Rao path must we know to compute its length? In a family of bivariate Gaussian distributions, the derivative of the length with respect to a single endpoint variance determines, up to algebraic extension, the one missing parameter needed to construct the path.

Several endpoint problems have explicit solutions. A univariate normal distribution is represented by a point of a rescaled hyperbolic half-plane, where both distance and interpolation have elementary expressions [@costa2015]. In any dimension, when the means agree, the mean stays fixed along a shortest path and the covariance follows the positive-definite matrix geodesic
$$
\Sigma(\tau)=\Sigma_p^{1/2}
  (\Sigma_p^{-1/2}\Sigma_q\Sigma_p^{-1/2})^\tau\Sigma_p^{1/2},
  \qquad 0\leq\tau\leq 1.
$$
@pinele2020 discuss this and other special cases, together with bounds for general pairs. Our example starts with equal means and moves one of them by an arbitrarily small amount in two distinct eigendirections of the relative covariance.

The geometry of the multivariate normal model is classical [@skovgaard1984]. Explicit solutions of the geodesic equations [@eriksen1987; @calvo1991] give $\operatorname{Exp}_p(\tau v)$ for prescribed initial data. Given two endpoints $p,q$, one must still find a solution of $\operatorname{Exp}_p(v)=q$ of least Fisher norm. Numerical approaches include shooting [@lawson2023] and direct approximation of the distance [@nielsen2023].

For $d\geq2$, @cortes2026 [Introduction and Theorem B] determine the range $[-1,2/7]$ of sectional curvatures at each Gaussian and note that no general closed form for the distance is known. We rule out a class of local formulas even where the curvature bound excludes conjugate points along the unique minimizing path.

To identify the unknown parameter, lift the geodesic to a symmetric space of positive-definite matrices [@kobayashi2023, Theorems A and B]. Once the endpoints of the horizontal lift are known, matrix powers give the entire path. Fixing the initial lift still leaves a choice of representatives of the target. In dimension two a single real number describes that choice. Appendix \ref{sec:nielsen} examines a proposed choice [@nielsen2023pmlr; @nielsen2024] whose projected midpoint can lie off the minimizing arc.

Write $\mathcal N_d$ for the manifold of normal distributions on $\mathbb R^d$ with positive-definite covariance. Consider the bivariate family
\begin{equation}\label{eq:family}
 p=\mathcal N(0,I_2),\qquad
 q_t=\mathcal N\!\left((\varepsilon,\varepsilon)^\top,
                \operatorname{diag}(t,2)\right),
 \qquad t\text{ near }8,
\end{equation}
where $\varepsilon>0$ is fixed and sufficiently small. Varying $t$ changes one target variance. We reserve $\tau$ for time along a single geodesic.

We call an endpoint formula *admissible* if, along affine lines in the endpoint coordinates, its outputs can be obtained locally from finite towers of differential fields. The permitted operations include algebraic functions, exponentials, logarithms, quadratures and solutions of finite linear differential systems. Definition \ref{def:admissible} specifies the full class and the required regularity along each line.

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
At $t=8$ in \eqref{eq:family}, the equal-mean distance formula gives
\[
  \lim_{\varepsilon\downarrow0}d_{\mathrm F}(p,q_8)
  =\sqrt{\frac{\log^2 8+\log^2 2}{2}}
  =\sqrt{5}\log 2 \approx 1.55
  <\pi\sqrt{7/2}\approx 5.88 .
\]
By continuity, we can take $\varepsilon>0$ small and then choose $U$ around $(p,q_8)$ with all distances below this threshold. The upper curvature bound $2/7$ then excludes conjugate points along every such minimizing geodesic \citep[Corollary~3.8(iii)]{cortes2026}. Uniqueness follows separately from the minimization in Lemma~\ref{lem:minimizer}. In a local frame, the minimizing fiber coordinate in \eqref{eq:lift} is a real analytic function of both endpoints (Section~\ref{sec:domains}).
\end{plainremark}

The midpoint assertion concerns the five coordinates of the distribution taken together. Any formula for an arbitrary fraction of the path would give these coordinates at $\tau=1/2$. These exclusions also apply to a formula defined on a dense open set of bivariate pairs, since every such set meets $U$ in a nonempty open set.

An absolute arc length raises a different question. To request the midpoint one would have to supply $d_{\mathrm F}(p,q)/2$, which is itself unknown. Two fixed lengths suffice to recover the missing parameter (Proposition \ref{prop:absolute}). Marginalization then gives the following consequence for general endpoints.

\begin{corollary}[Formulas valid for all endpoint pairs]\label{cor:all-pairs}
For each fixed $d\geq 2$, neither the Fisher--Rao distance nor a choice of minimizing midpoint has an admissible formula valid on all of $\mathcal N_d\times\mathcal N_d$. The same conclusion holds for evaluating a minimizing geodesic at an arbitrary prescribed fraction of its length or at an arbitrary prescribed arc length from the source.
\end{corollary}

For \eqref{eq:family} we can say more about the distance $f(t)=d_{\mathrm F}(p,q_t)$. A nonzero polynomial over $\mathbb C(t)$ relates $f,f',f''$, and none relates $f,f'$ alone (Corollary \ref{cor:distance-order}). Thus the distance has algebraic differential order two along this family. The distinction between order and explicit solvability matters here, since even elementary functions can have order two.

## The class of endpoint formulas

Along an affine line in the means and covariances, rational expressions in the endpoints belong to $\mathbb C(t)$. Which functions can we obtain by enlarging this field in finitely many steps? We work with fields closed under $D=d/dt$. A meromorphic germ records a local function up to agreement on a smaller neighborhood. Complex germs allow local choices of roots and logarithms at regular inputs.

\begin{definition}\label{def:admissible}
An admissible tower is a finite chain of differential fields of meromorphic germs at a common point, starting at $\mathbb C(t)$, with constant field $\mathbb C$ throughout. Each step $k\subseteq F$ is of one of the following types.
\begin{enumerate}
\item The ordinary transcendence degree of $F/k$ is at most one.
\item $F/k$ is a strongly normal extension in the sense of Kolchin.
\item $F$ is generated as a differential field over $k$ by a local inverse value $T=\phi^{-1}(g)$, where $g\in k$ and $\phi'(z)=\exp(-P(z))$ for a fixed polynomial $P\in\mathbb C[z]$.
\end{enumerate}
An endpoint formula is admissible if it satisfies the following condition on every nonconstant affine line segment of endpoint pairs in its domain. Each open subinterval contains a nonempty open subinterval on which, locally, every scalar output is a pointwise choice from a finite list of regular branches belonging to admissible towers. For a path evaluator, impose this condition after fixing any fraction or absolute length valid throughout the segment. The derivative in every step is the total derivative along that line.
\end{definition}

Here a regular branch is analytic at the point in question. Its values may be complex, provided the selected value equals the required real output. This definition permits finite comparisons and separate choices for different coordinates. It requires regular branches on subintervals even on special lines where a particular expression might be singular. This qualification matters in higher dimensions, where the proof tests a formula on pairs with independent standard normal coordinates in common.

The first type includes algebraic functions, primitives, exponentials and logarithms. For a regular solution of a first-order algebraic differential equation over $k$, the derivative is algebraic over the field generated by the solution. Differentiating its separable minimal polynomial keeps all higher derivatives in that algebraic extension. For instance, a regular branch of the Lambert function satisfies $DW(g)=(Dg/g)W(g)/(1+W(g))$ where the quotient is defined.

The second type includes Picard–Vessiot extensions generated by fundamental matrices of finite linear systems [@vanderput2003]. We spell out the property of strong normality used in Section \ref{sec:algebra}.

The third type includes the inverse error function up to constant rescaling. Differentiating $\phi(T)=g$ gives $DT=(Dg)e^{P(T)}$. Thus one inverse can introduce two quantities, $T$ and $e^{P(T)}$, whose derivatives are coupled. This is why the proof treats these inverses separately. When a special function has a varying parameter, an equation for its partial derivative in one argument alone does not establish admissibility.

## Idea of the proof

With the initial lift fixed, the squared distance is the minimum of a function of one real variable $w$. At the minimum two spectral logarithms $L_X$ and $L_Y$ satisfy $L_X=R L_Y$, where $R$ is algebraic in $(t,w)$. Differentiation recovers both logarithms from $w$ and $Dw$ up to algebraic extension. Conversely, their ratio determines $w$ algebraically (Section \ref{sec:bivariate}).

The key question is whether a formula could bypass the minimization. Section \ref{sec:observables} shows that either the midpoint or the derivative of the distance would recover $w$ up to algebraic extension. The same is true of two observations at fixed arc lengths. It therefore suffices to exclude $w$ even after algebraic extensions of admissible towers.

Section \ref{sec:algebra} asks which step could first make $w$ algebraic. A step of transcendence degree one would make a nontrivial constant linear combination of $dX/X$ and $dY/Y$ exact. Their residues rule this out. Linear systems can introduce many independent quantities at once. For strongly normal extensions, including those generated by fundamental matrices, we compare two copies of the field. The two logarithmic derivatives would already be algebraic over the preceding field, so two successive integrations would suffice. Each integration falls under the first case. The inverse functions require a separate argument using the differential equation for $w$.

Appendix \ref{sec:verification} describes the scope of the Lean proofs, including the role of a universal differential field for strongly normal extensions.

\input{bivariate-family}
\input{endpoint-observables}
\input{differential-algebra}

# Discussion

At $\varepsilon=0$ the target in \eqref{eq:family} has the same mean as the source. The quadratic in \eqref{eq:spectral-roots} then has roots
$$
 x=\frac{2t+1+w^2}{\sqrt{2t}},\qquad y=\frac{t+2}{\sqrt{2t}}.
$$
Only $x$ varies along the fiber. Moving the target mean slightly in both eigendirections introduces the linear term $p_1w$ in $xy$. Both roots now vary with $w$, and the zeros and poles of $X,Y$ give two independent residue tests. Throughout this change the minimizer remains unique and varies analytically with the endpoints.

For fixed small $\varepsilon>0$, the derivative of the distance recovers the minimizing coordinate up to algebraic extension. The distance and the coordinate have the same differential order, namely two. Order alone would tell us little about explicit solvability. For example, the elementary function $e^t+e^{\sqrt{2}t}$ also has order two over $\mathbb C(t)$. Its value and derivative recover the two exponentials, which are algebraically independent since distinct monomials have distinct exponential rates.

Equation \eqref{eq:gauge-system} gives a local nonlinear system for the minimizing branch. The order result supplies neither initial data nor a rule for selecting the minimizing solution. Our results leave open representations using special functions outside Definition \ref{def:admissible} and give no bound on the cost of numerical approximation.

Uniqueness for arbitrary pairs and the existence of formulas at other individual interpolation times remain open here. In higher dimensions the proof uses product pairs, which have empty interior. Does the obstruction hold on an open set of pairs when the added coordinates may also correlate with the original two?

\appendix
\input{midpoint-counterexample}
\input{verification}
