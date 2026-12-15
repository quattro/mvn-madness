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
  The Fisher–Rao exponential map of the multivariate normal family has an explicit matrix formula. Given two endpoint distributions, the initial velocity of a shortest path must still be determined. We prove that neither the midpoint nor the length of a shortest path admits an endpoint formula in a class containing elementary functions, quadratures, solutions of scalar first-order algebraic differential equations, and solutions of finite linear differential systems. The obstruction already occurs on an open set of bivariate Gaussian pairs with a unique minimizing geodesic. In a symmetric-space lift the endpoint condition leaves a single scalar parameter. Stationarity couples two spectral logarithms. The logarithmic differentials of their arguments have independent residues, which obstruct their construction in the specified towers. The minimizing parameter itself satisfies an algebraic differential equation of order two. A marginalization argument extends the obstruction to formulas valid for every pair in any fixed dimension greater than two. In dimension one the lift gives the classical hyperbolic distance.
---

# Introduction

Given two normal distributions $p$ and $q$, which distribution lies halfway between them in Fisher–Rao distance? In one dimension a change of mean and scale moves a point in the hyperbolic plane, so the midpoint and the distance can both be written explicitly [@costa2015]. There is a second instructive case in any dimension. When the means agree, the covariance follows the positive-definite matrix geodesic
$$
\Sigma(\tau)=\Sigma_p^{1/2}
  (\Sigma_p^{-1/2}\Sigma_q\Sigma_p^{-1/2})^{\tau}\Sigma_p^{1/2},
  \qquad 0\leq\tau\leq 1.
$$
This path is minimizing in the full Gaussian family [@pinele2020]. The question becomes harder when the mean moves in two distinct eigendirections of the relative covariance. We will see that an arbitrarily small displacement in both directions suffices to change which endpoint functions can be expressed.

For prescribed initial data, the geodesic equations have long been solvable. @skovgaard1984 derived the Riemannian geometry of the normal model. @eriksen1987 and, by a different construction, @calvo1991 obtained explicit geodesics from an initial point and tangent vector. These formulas evaluate $\operatorname{Exp}_p(\tau v)$ from the initial velocity $v$. Given $p,q$, one seeks a minimizing solution of $\operatorname{Exp}_p(v)=q$. Numerical shooting varies $v$ to reduce the endpoint error. @kobayashi2023 [Theorem A] exhibited a symmetric space in which every Gaussian geodesic has a horizontal lift. This gives a matrix-power interpolation once the appropriate representative over $q$ is known.

For several special endpoint configurations, intrinsic distances and bounds are available [@pinele2020]. For numerical evaluation, @nielsen2023 approximates lengths by summing local contributions along discretized curves. Here we ask whether the unknown representative, or just the midpoint or length it determines, can be expressed by a finite sequence of operations on the endpoints.

We study this question for a class of formulas that includes finite expressions in algebraic functions, exponentials, and logarithms. We also allow integration and several standard ways to introduce special functions. Such a class must be specified. Adjoining the solution of an arbitrary implicit equation would allow one to adjoin the missing endpoint parameter directly. The following theorem states the geometric result. Definition \ref{def:admissible} below gives the precise meaning of admissibility.

\begin{theorem}[Gaussian endpoint formulas]\label{thm:main}
There is a nonempty open subset of pairs of nonsingular bivariate normals on which the minimizing Fisher--Rao geodesic is unique. On this set neither its midpoint nor its length admits an admissible endpoint formula, even locally. Hence neither admits one on a dense open set of bivariate endpoint pairs. The same conclusions hold for a formula that evaluates the minimizing path at a supplied fraction of its length, or at a supplied absolute arc length from the source. In every fixed dimension $d>2$, none of these outputs admits an admissible formula valid for all endpoint pairs.
\end{theorem}

The path assertion concerns an evaluator that accepts the time or length as an argument. The midpoint assertion is stronger in one respect, since its time is prescribed in advance. In dimension two the obstruction is already present for the source and target
\begin{equation}\label{eq:family}
 p=\mathcal N(0,I_2),\qquad
 q_t=\mathcal N\!\left((\varepsilon,\varepsilon)^\top,
                \operatorname{diag}(t,2)\right),
 \qquad t\text{ near }8,
\end{equation}
for every sufficiently small fixed $\varepsilon>0$. Here $t$ varies the endpoint covariance. We reserve $\tau$ for time along a geodesic.

## The class of endpoint formulas

An identity between endpoint formulas on an open set must hold along each regular one-parameter family of endpoints in that set. Along \eqref{eq:family}, rational functions of the input entries belong to $\mathbb C(t)$. We can therefore ask whether an output, regarded as a function of $t$, can belong to a larger field built in finitely many steps. A *differential field* is a field closed under a specified derivation, here $D=d/dt$. The use of complex germs permits local choices of logarithms and algebraic roots at regular real endpoints.

\begin{definition}\label{def:admissible}
On an affine one-parameter slice of the endpoint entries, an admissible formula has coordinate germs in a common finite tower of ordinary differential fields over $\mathbb C(t)$. We take local meromorphic branches and permit finite comparisons and algebraic branch choices. All fields have constants $\mathbb C$. Each extension $K\subset F$ is of one of the following types.
\begin{enumerate}
\item The ordinary transcendence degree of $F/K$ is at most one.
\item $F/K$ is strongly normal in the sense of Kolchin.
\item For $g\in K$, one adjoins a local inverse value $T=\phi^{-1}(g)$ and its derivatives, where $\phi'(z)=\exp(-P(z))$ for a fixed polynomial $P\in\mathbb C[z]$.
\end{enumerate}
An endpoint formula on a domain must have such a restriction on regular subintervals of the slices in its domain. For a path evaluator this condition applies after fixing the requested fraction or arc length. All defining differential relations are interpreted in the total derivative along the slice.
\end{definition}

The first type includes algebraic extensions and primitives. For $h\in K$, adjoining $e^h$ or a branch of $\log h$ also gives a step of the first type. A scalar first-order algebraic differential equation has the same property on a regular branch because the derivative is algebraic over the field generated by the solution. For example, $W(g)e^{W(g)}=g$ gives $D W(g)=(Dg/g)W(g)/(1+W(g))$, wherever the expression is regular. The second type includes Picard–Vessiot extensions, so it permits fundamental matrices of linear systems of arbitrary finite rank [@vanderput2003]. Strong normality means that each differential embedding of the finitely differentially generated extension over its base preserves the field after adjoining the constants of a common universal differential overfield. The third type includes the inverse error function, up to constant rescaling. For special functions with a varying parameter, the differential equation used to justify a step must remain a nonzero relation in $D$ after restriction.

## Idea of the proof

In the bivariate lift the representatives over $q_t$ form a one-parameter family of positive-definite matrices $G(w)$. Once $w$ is known, the midpoint comes from $G(w)^{1/2}$. The first task is to identify the minimizing representative. For small positive $\varepsilon$ its parameter $w(t)$ is unique, varies analytically, and minimizes a sum of squares of two spectral logarithms. Stationarity relates those logarithms with an algebraic coefficient. Differentiation then recovers both logarithms from $w(t)$ and its derivative.

Why must an endpoint formula determine this auxiliary coordinate? Section \ref{sec:observables} answers this for the midpoint by squaring its lift, and for the distance by differentiating the minimum with respect to $t$. It also shows where the univariate case departs from this argument.

The obstruction itself comes from the zeros and poles of the two spectral functions. Their logarithmic differentials have independent residue vectors. A single new algebraically independent variable cannot support both of the relative differentials that stationarity supplies. Section \ref{sec:algebra} gives this argument, using the valuation method familiar from @rosenlicht1969, and treats strongly normal extensions and the specified inverse functions.

\input{bivariate-family}
\input{endpoint-observables}
\input{differential-algebra}

# Discussion

The obstruction concerns the inversion of the endpoint condition. Along the family \eqref{eq:family} the fiber has only one free parameter and its minimizing value varies analytically. Thus neither competing minima nor a change of minimizing branch accounts for the failure of an elementary endpoint formula. At $\varepsilon=0$ the means agree and the matrix-power formula in the introduction applies. For small $\varepsilon>0$ the stationarity condition couples two logarithms whose arguments have independent divisors. This is the feature that the one-dimensional Gaussian family lacks.

The differential order gives a useful limit on the conclusion. On the chosen family the minimizing parameter satisfies an algebraic differential equation of order two, and it satisfies none of order one over $\mathbb C(t)$ (Proposition \ref{prop:exact-order}). Allowing the solution of an arbitrary nonlinear second-order equation as a single operation would therefore go beyond the theorem.
