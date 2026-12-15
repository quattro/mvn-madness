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
  \numberwithin{equation}{section}
  \renewcommand{\bibfont}{\small}
  \setlength{\bibsep}{4pt plus 1pt}
  \providecommand{\doi}[1]{\href{https://doi.org/#1}{\nolinkurl{#1}}}
abstract: |
  The Fisher–Rao exponential map for Gaussian distributions is explicit. Can the midpoint or length of a shortest geodesic be expressed directly in terms of two Gaussian distributions? We prove a local obstruction on a nonempty open set of bivariate endpoint pairs with a unique minimizer. The class of formulas includes elementary functions, quadratures, regular solutions of first-order algebraic differential equations, strongly normal extensions, and specified inverse integrals. In a symmetric-space lift, one scalar coordinate selects the endpoint representative. Stationarity determines two spectral logarithms whose arguments have independent vectors of orders on an algebraic curve. To handle strongly normal extensions we compare two field copies, one preserving differentiation and one fixing the enlarged constants. This reduces the problem to two primitive adjunctions, which the residue calculation excludes. Marginalization rules out a formula valid for every pair in any higher fixed dimension. The obstruction disappears in the univariate model, where the classical hyperbolic formula applies.
---

# Introduction

Given two Gaussian distributions, which distribution lies halfway along a shortest path between them in the Fisher metric? One could solve the geodesic boundary value problem and evaluate the path at its midpoint. Could one find that midpoint more directly, or at least compute the distance without reconstructing the path? We exhibit a family of bivariate endpoints for which the midpoint, or even the derivative of the distance with respect to one variance, determines the missing parameter of the geodesic up to algebraic extension.

Several endpoint problems have explicit solutions. A univariate normal distribution is represented by a point of a rescaled hyperbolic half-plane, where both distance and interpolation have elementary expressions [@costa2015]. In any dimension, when the means agree, the mean stays fixed along a shortest path and the covariance follows the positive-definite matrix geodesic
$$
\Sigma(\tau)=\Sigma_p^{1/2}
  (\Sigma_p^{-1/2}\Sigma_q\Sigma_p^{-1/2})^\tau\Sigma_p^{1/2},
  \qquad 0\leq\tau\leq 1.
$$
@pinele2020 discuss this and other special cases, together with bounds for general pairs. Our example starts with equal means and moves one of them by an arbitrarily small amount in two distinct eigendirections of the relative covariance.

The distinction between initial and boundary data is central here. @skovgaard1984 developed the Riemannian geometry of the multivariate normal model. @eriksen1987 and @calvo1991 obtained explicit solutions of the geodesic equations for prescribed initial data. Given a tangent vector $v$ at $p$, these constructions evaluate $\operatorname{Exp}_p(\tau v)$. Given $p$ and $q$, one must still find a solution of $\operatorname{Exp}_p(v)=q$ of least Fisher norm. @lawson2023 review this distinction and describe numerical shooting methods. @nielsen2023 develops numerical approximations to Fisher–Rao distance.

A geometric way to see the remaining choice comes from @kobayashi2023 [Theorems A and B]. A Gaussian geodesic lifts horizontally to a symmetric space of positive-definite matrices. Once the endpoints of the horizontal lift are known, one can interpolate by matrix powers or obtain the midpoint as a limit of arithmetic and harmonic means. The projection forgets part of the lifted endpoint. In dimension two the missing data amount to a single real number.

@nielsen2023pmlr [Eqs. (6)–(9)] proposes to form two matrix representatives directly from the distributions and project the matrix geodesic between them. The choice of representatives matters. In Remark \ref{rem:representatives} we check the printed construction and show why even choosing a valid representative with zero skew part can give the wrong path. This raises the more general question of whether any finite formula in a specified class can solve the endpoint problem.

\begin{theorem}[Gaussian endpoint formulas]\label{thm:main}
There is a nonempty open set of pairs of nonsingular bivariate normal distributions on which the constant-speed minimizing Fisher--Rao geodesic is unique. No neighborhood of any pair in this set admits a formula in the sense of Definition~\ref{def:admissible} for either the midpoint distribution or the distance. The same holds for a formula evaluating the minimizing path at a supplied fraction of its length or at a supplied absolute arc length from the source.

Consequently none of these outputs has such a formula on a dense open set of bivariate pairs. In each fixed dimension greater than two, none has such a formula valid for every pair.
\end{theorem}

The midpoint assertion concerns the five coordinates of the distribution taken together. The path assertions concern evaluators accepting all valid values of the additional argument. The proof starts with a one-parameter family
\begin{equation}\label{eq:family}
 p=\mathcal N(0,I_2),\qquad
 q_t=\mathcal N\!\left((\varepsilon,\varepsilon)^\top,
                \operatorname{diag}(t,2)\right),
 \qquad t\text{ near }8,
\end{equation}
for every sufficiently small fixed $\varepsilon>0$. The variable $t$ changes one endpoint variance. We reserve $\tau$ for time along the geodesic.

## The class of endpoint formulas

A formula for a domain of endpoint pairs must in particular compute the output as one variance varies along \eqref{eq:family}, whenever this family lies in the domain. Along an affine line in the entries of the means and covariances, rational expressions in the input belong to $\mathbb C(t)$. We ask how far one can enlarge this field in finitely many steps. A differential field here is a field closed under the single derivative $D=d/dt$. A meromorphic germ records a local function up to agreement on a smaller neighborhood. Working with complex germs permits a local choice of roots and logarithms at regular real inputs.

\begin{definition}\label{def:admissible}
An admissible tower is a finite chain of differential fields of meromorphic germs at a common point, starting at $\mathbb C(t)$, with constant field $\mathbb C$ throughout. Each step $k\subseteq F$ is of one of the following types.
\begin{enumerate}
\item The ordinary transcendence degree of $F/k$ is at most one.
\item $F/k$ is a strongly normal extension in the sense of Kolchin.
\item $F$ is generated as a differential field over $k$ by a local inverse value $T=\phi^{-1}(g)$, where $g\in k$ and $\phi'(z)=\exp(-P(z))$ for a fixed polynomial $P\in\mathbb C[z]$.
\end{enumerate}
An endpoint formula is admissible if it satisfies the following condition on every nonconstant affine line segment of endpoint pairs in its domain. Each open subinterval contains a nonempty open subinterval on which, locally, every scalar output is a pointwise choice from a finite list of regular branches belonging to admissible towers. For a path evaluator, impose this condition after fixing any fraction or absolute length valid throughout the segment. The derivative in every step is the total derivative along that line.
\end{definition}

This definition permits finite comparisons and separate choices for different coordinates. It requires regular branches on subintervals even on special lines where a particular expression might be singular. The definition therefore makes a substantive assumption about the domain of a proposed formula.

The first type includes algebraic functions, primitives, exponentials and logarithms. For a regular solution of a first-order algebraic differential equation over $k$, the derivative is algebraic over the field generated by the solution. Differentiating its separable minimal polynomial keeps all higher derivatives in that algebraic extension. For instance, a regular branch of the Lambert function satisfies $DW(g)=(Dg/g)W(g)/(1+W(g))$ where the quotient is defined. The second type includes Picard–Vessiot extensions generated by fundamental matrices of finite linear systems [@vanderput2003]. We spell out the property of strong normality used in Section \ref{sec:algebra}. The third type includes the inverse error function up to constant rescaling. When a special function has a varying parameter, an equation for its partial derivative in one argument alone does not establish admissibility.

## Idea of the proof

Section \ref{sec:bivariate} reduces the boundary value problem to minimizing the squared distance to a one-dimensional fiber. The minimizing coordinate $w(t)$ is unique and analytic near the endpoints of interest. Two logarithms $L_X=\log X$ and $L_Y=\log Y$ of algebraic functions of $(t,w)$ enter the distance. Stationarity gives $L_X=R L_Y$ with $R$ algebraic in $(t,w)$. Differentiating this equation recovers both logarithms from $w$ and $Dw$ up to algebraic extension. Conversely, their ratio determines $w$ algebraically.

Section \ref{sec:observables} explains why neither taking a midpoint nor retaining only the distance avoids this coordinate. Squaring a lift of the midpoint determines $w$ algebraically. For the distance the corresponding operation is differentiation with respect to the endpoint variance.

Section \ref{sec:algebra} asks which step of a proposed tower could first make $w$ algebraic. Two places on the spectral curve give independent residue conditions, which exclude a step of transcendence degree one. The main difficulty is that a linear system can introduce many algebraically independent functions at once. We compare a differential copy of the extension with the original field, then use a second embedding into a field of constants. This shows that both $DL_X$ and $DL_Y$ would already be algebraic over the preceding field. Two integrations would then suffice to recover the logarithms, contradicting the residue argument. A separate calculation using the differential equation of $w$ treats the inverse integrals.

\input{bivariate-family}
\input{endpoint-observables}
\input{differential-algebra}

# Discussion

The obstruction occurs near a pair with an elementary interpolating path. At $\varepsilon=0$ in \eqref{eq:family}, the mean is fixed and the optimal fiber coordinate is zero. A small positive $\varepsilon$ introduces a linear term in the spectral product. This makes both spectral arguments nonconstant as functions on the fiber and allows two independent residue tests. The minimizing path remains unique throughout the perturbation. The difficulty in evaluating the endpoint map therefore persists even when there is no ambiguity about which geodesic to select.

The scope of the result depends on the operations allowed. Proposition \ref{prop:exact-order} shows that the minimizing coordinate on our slice satisfies an algebraic differential equation of order two and none of order one over $\mathbb C(t)$. In particular, the coupled system \eqref{eq:gauge-system} gives a local description of this coordinate if one allows nonlinear systems with suitable initial data. The order calculation alone supplies neither initial values from the endpoints nor a rule for selecting a solution of an implicit equation. The theorem leaves open representations using other inverse functions or special functions outside Definition \ref{def:admissible}. It gives no bound on numerical approximation or on the cost of solving the boundary value problem to a prescribed accuracy.

There are geometric limits as well. The argument supplies one open set of bivariate pairs. It does not classify all endpoint families admitting formulas, settle each individual interpolation time, or establish uniqueness of minimizing paths for arbitrary pairs. In higher dimensions the argument uses a family of product distributions. An open-set obstruction in those dimensions remains to be shown.

## Scope of the formal verification

The Lean development checks the obstruction on affine lines through a nonempty open set of bivariate pairs. At every nearby parameter on each such line it excludes the distance, the midpoint coordinates taken together, and the pair of path values used for absolute arc length. The proof allows a separate finite list of branches for each scalar coordinate and each evaluation. It checks closure under finite composita for all three types of step in Definition \ref{def:admissible}.

For strongly normal extensions, the formal proof derives \eqref{eq:copies} from the universal-field formulation in Section \ref{sec:algebra}. It uses the defining embedding property of a universal overfield for finitely differentially generated extensions of $F$. The proof takes such a field as a parameter and does not construct one. A separate calculation proves \eqref{eq:copies} for fields generated by a fundamental matrix. The higher-dimensional proof uses the matrix inequality in Section \ref{sec:observables}, equality of the two path-length infima, and preservation of constant speed for minimizing paths between product endpoints.

The formal statements use the Gaussian Fisher metric \eqref{eq:metric} in coordinates, $C^1$ curves, and differential fields of meromorphic germs. To apply the result to a proposed expression, one must check its branch regularity and differential relations on the relevant endpoint lines, as required by Definition \ref{def:admissible}.
