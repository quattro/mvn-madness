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
  \setlength{\bibsep}{2.5pt plus 1pt minus 0.5pt}
  \providecommand{\doi}[1]{\href{https://doi.org/#1}{\nolinkurl{#1}}}
abstract: |
  The Fisher–Rao exponential map gives a Gaussian geodesic from its initial position and velocity. Given two endpoints, can one express the midpoint or the distance directly? We exhibit an open set of bivariate Gaussian pairs with a unique minimizing geodesic on which neither quantity has a local formula in a specified class. The class includes elementary functions, quadratures, regular solutions of first-order algebraic differential equations, strongly normal extensions, and certain inverse integrals. On an explicit family parametrized by one endpoint variance, the least order of an algebraic differential equation for the distance is two. The proof reduces the endpoint problem to minimization over a single coordinate in a symmetric space. The derivative of the distance determines this coordinate up to algebraic extension. We exclude the proposed formulas by comparing two copies of a differential field and computing residues on an algebraic curve. Marginalization extends the obstruction to formulas valid for all pairs in each dimension greater than two.
---

# Introduction

How much of a shortest Fisher–Rao geodesic must we know to compute its length? The distance between two Gaussian distributions is a single number, whereas a geodesic specifies a mean and a covariance at every point. We show that even the variation of the distance with one endpoint variance can determine the missing parameter of the geodesic up to algebraic extension. This yields both an obstruction to endpoint formulas and an exact differential order for the distance on a bivariate family.

Several endpoint problems have explicit solutions. A univariate normal distribution is represented by a point of a rescaled hyperbolic half-plane, where both distance and interpolation have elementary expressions [@costa2015]. In any dimension, when the means agree, the mean stays fixed along a shortest path and the covariance follows the positive-definite matrix geodesic
$$
\Sigma(\tau)=\Sigma_p^{1/2}
  (\Sigma_p^{-1/2}\Sigma_q\Sigma_p^{-1/2})^\tau\Sigma_p^{1/2},
  \qquad 0\leq\tau\leq 1.
$$
@pinele2020 discuss this and other special cases, together with bounds for general pairs. Our example starts with equal means and moves one of them by an arbitrarily small amount in two distinct eigendirections of the relative covariance.

The distinction between initial and boundary data is central here. @skovgaard1984 developed the Riemannian geometry of the multivariate normal model. @eriksen1987 and @calvo1991 obtained explicit solutions of the geodesic equations for prescribed initial data. Given a tangent vector $v$ at $p$, these constructions evaluate $\operatorname{Exp}_p(\tau v)$. Given $p$ and $q$, one must still find a solution of $\operatorname{Exp}_p(v)=q$ of least Fisher norm. @lawson2023 review this distinction and describe numerical shooting methods. @nielsen2023 develops numerical approximations to Fisher–Rao distance.

A geometric way to see the remaining choice comes from @kobayashi2023 [Theorems A and B]. A Gaussian geodesic lifts horizontally to a symmetric space of positive-definite matrices. Once the endpoints of the horizontal lift are known, one can interpolate by matrix powers or obtain the midpoint as a limit of arithmetic and harmonic means. The projection forgets part of the lifted endpoint. In dimension two the missing data amount to a single real number.

@nielsen2023pmlr [Section 2.2] proposes to form two matrix representatives directly from the distributions and project the matrix geodesic between them. Section \ref{sec:nielsen} examines this prescription and the revised algorithm of @nielsen2024. A scalar example shows that the proposed midpoint can lie off the minimizing arc, which invalidates the relative error guarantee for the associated subdivision algorithm. In dimension two, even a valid representative with zero skew part can give the wrong path (Remark \ref{rem:representatives}). This raises the more general question of whether any finite formula in a specified class can solve the endpoint problem.

Write $\mathcal N_d$ for the manifold of normal distributions on $\mathbb R^d$ with positive-definite covariance. We call an endpoint formula *admissible* if, along affine lines in the endpoint coordinates, its outputs can be obtained locally from finite towers of differential fields. The permitted operations include algebraic functions, exponentials, logarithms, quadratures and solutions of finite linear differential systems. Definition \ref{def:admissible} specifies the full class and the required regularity along each line.

\begin{theorem}[Local obstruction to Gaussian endpoint formulas]\label{thm:main}
There exists a nonempty open set $U\subset\mathcal N_2\times\mathcal N_2$ such that each $(p,q)\in U$ is joined by a unique constant-speed minimizing Fisher--Rao geodesic $\gamma_{p,q}\colon[0,1]\to\mathcal N_2$. Neither of the maps
\[
  (p,q)\longmapsto\gamma_{p,q}(1/2),
  \qquad
  (p,q)\longmapsto d_{\mathrm F}(p,q)
\]
has an admissible formula on any nonempty open subset of $U$.
\end{theorem}

The midpoint assertion concerns the five coordinates of the distribution taken together. An evaluator accepting an arbitrary fraction $\tau$ of the path length would give the midpoint at $\tau=1/2$. All three obstructions persist on any dense open domain of bivariate pairs, since such a domain meets $U$ in a nonempty open set.

An evaluator accepting an absolute arc length presents a separate difficulty. The input that gives the midpoint is $d_{\mathrm F}(p,q)/2$, which depends on the unknown distance. Proposition \ref{prop:absolute} resolves this by using two fixed lengths. Combining the bivariate results with marginalization gives the following consequence for arbitrary endpoints.

\begin{corollary}[Formulas valid for all endpoint pairs]\label{cor:all-pairs}
For each fixed $d\geq 2$, neither the Fisher--Rao distance nor a choice of minimizing midpoint has an admissible formula valid on all of $\mathcal N_d\times\mathcal N_d$. The same conclusion holds for evaluating a minimizing geodesic at an arbitrary prescribed fraction of its length or at an arbitrary prescribed arc length from the source.
\end{corollary}

The proof starts with a one-parameter family
\begin{equation}\label{eq:family}
 p=\mathcal N(0,I_2),\qquad
 q_t=\mathcal N\!\left((\varepsilon,\varepsilon)^\top,
                \operatorname{diag}(t,2)\right),
 \qquad t\text{ near }8,
\end{equation}
where $\varepsilon>0$ is fixed and sufficiently small. Varying $t$ changes one target variance. We reserve $\tau$ for time along a single geodesic.

On this family we can say precisely how the distance $f(t)=d_{\mathrm F}(p,q_t)$ depends on $t$. A nonzero polynomial over $\mathbb C(t)$ relates $f,f',f''$, and no such polynomial relates $f,f'$ alone. Thus the least order of an algebraic differential equation for $f$ is two (Corollary \ref{cor:distance-order}). This assertion concerns the family \eqref{eq:family}. The open-set assertion in Theorem \ref{thm:main} concerns the existence of formulas.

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

Here a regular branch is analytic at the point in question. Its values may be complex, provided the selected value equals the required real output. This definition permits finite comparisons and separate choices for different coordinates. It requires regular branches on subintervals even on special lines where a particular expression might be singular. The definition therefore makes a substantive assumption about the domain of a proposed formula.

The first type includes algebraic functions, primitives, exponentials and logarithms. For a regular solution of a first-order algebraic differential equation over $k$, the derivative is algebraic over the field generated by the solution. Differentiating its separable minimal polynomial keeps all higher derivatives in that algebraic extension. For instance, a regular branch of the Lambert function satisfies $DW(g)=(Dg/g)W(g)/(1+W(g))$ where the quotient is defined. The second type includes Picard–Vessiot extensions generated by fundamental matrices of finite linear systems [@vanderput2003]. We spell out the property of strong normality used in Section \ref{sec:algebra}. The third type includes the inverse error function up to constant rescaling. When a special function has a varying parameter, an equation for its partial derivative in one argument alone does not establish admissibility.

## Idea of the proof

Section \ref{sec:bivariate} reduces the boundary value problem to minimizing the squared distance to a one-dimensional fiber. The minimizing coordinate $w(t)$ is unique and analytic near the endpoints of interest. Two logarithms $L_X=\log X$ and $L_Y=\log Y$ of algebraic functions of $(t,w)$ enter the distance. Stationarity gives $L_X=R L_Y$ with $R$ algebraic in $(t,w)$. Differentiating this equation recovers both logarithms from $w$ and $Dw$ up to algebraic extension. Conversely, their ratio determines $w$ algebraically.

Section \ref{sec:observables} recovers $w$ algebraically by squaring a lift of the midpoint or by differentiating the distance with respect to the endpoint variance. The two observations in Proposition \ref{prop:absolute} also determine $w$ algebraically. Section \ref{sec:domains} extends these calculations from the family \eqref{eq:family} to the open set in Theorem \ref{thm:main} and proves Corollary \ref{cor:all-pairs} by marginalization.

Section \ref{sec:algebra} asks which step of a proposed tower could first make $w$ algebraic. Two places on the spectral curve give independent residue conditions, which exclude a step of transcendence degree one. The main difficulty is that a linear system can introduce many algebraically independent functions at once. We compare a differential copy of the extension with the original field, then use a second embedding into a field of constants. This shows that both $DL_X$ and $DL_Y$ would already be algebraic over the preceding field. Two integrations would then suffice to recover the logarithms, contradicting the residue argument. A separate calculation using the differential equation of $w$ treats the inverse integrals.

\input{bivariate-family}
\input{endpoint-observables}
\input{differential-algebra}

# Discussion

The obstruction occurs near a pair with an elementary interpolating path. At $\varepsilon=0$ in \eqref{eq:family}, the mean is fixed and the optimal fiber coordinate is zero. A small positive $\varepsilon$ introduces a linear term in the spectral product. This makes both spectral arguments nonconstant as functions on the fiber and allows two independent residue tests. The minimizing path remains unique throughout the perturbation. The difficulty in evaluating the endpoint map therefore persists even when there is no ambiguity about which geodesic to select.

Proposition \ref{prop:exact-order} and Corollary \ref{cor:distance-order} give the same differential order for the minimizing coordinate and the distance. An order bound alone would give little information about explicit formulas. For example, $e^t+e^{\sqrt{2}t}$ also has order two over $\mathbb C(t)$, yet is elementary. The two exponentials are recovered from the function and its derivative and are algebraically independent, since distinct monomials have distinct exponential rates. The obstruction in Theorem \ref{thm:main} requires the additional arguments of Section \ref{sec:algebra}.

Equation \eqref{eq:gauge-system} gives a local nonlinear system for the minimizing branch. Its use requires initial data. The order result supplies neither those data nor a rule for selecting the minimizing solution. The theorem leaves open representations using special functions outside Definition \ref{def:admissible} and gives no bound on the cost of numerical approximation.

There are geometric limits as well. The argument supplies one open set of bivariate pairs. It does not classify all endpoint families admitting formulas, settle each individual interpolation time, or establish uniqueness of minimizing paths for arbitrary pairs. In higher dimensions the argument uses a family of product distributions. An open-set obstruction in those dimensions remains to be shown.

## Scope of the formal verification

The Lean development formalizes Definition \ref{def:admissible} and proves Theorem \ref{thm:main} and Proposition \ref{prop:absolute} on the same open set. The proof passes from germs to domains by restricting a proposed formula to an affine segment. The obstruction holds at every point of a sufficiently short segment, so it holds on whichever regular subinterval the formula supplies. For the two fixed lengths, successive restrictions give a common subinterval even if the two evaluations use different branches and towers. Lean also proves Corollary \ref{cor:all-pairs} for any choice of a constant-speed minimizing path for each endpoint pair.

The geometric formalization starts from the Fisher metric \eqref{eq:metric} in coordinates and defines distance as the infimum of lengths of $C^1$ curves. For every positive diagonal target it proves equality of the two infima underlying \eqref{eq:lift-distance}. It proves attainment and uniqueness on the family used for the obstruction. The general attainment argument in Section \ref{sec:bivariate} and the zero skew comparison in Remark \ref{rem:representatives} lie outside the formalization.

For Proposition \ref{prop:nielsen}, Lean computes the principal square root and proves the length bound for every $C^1$ path through its projection. For Corollary \ref{cor:nielsen} it proves the strict error bound for the unsplit estimate and for arbitrary finite subdivisions retaining the proposed midpoint. The application to even uniform partitions and the observations in Remark \ref{rem:nielsen} are given in the text.

For Corollary \ref{cor:distance-order}, Lean identifies the squared Fisher distance with the sum of the squared spectral logarithms. It proves algebraic independence of $f,Df$, algebraicity of $D^2f$ over $\mathbb C(t,f,Df)$, and ordinary transcendence degree two for the field generated by all derivatives over $\mathbb C(t)$.

Lean proves that each tower in Definition \ref{def:admissible} is contained in a tower to which the obstruction applies. For a strongly normal step $F/k$, it derives \eqref{eq:copies} for common differential overfields $E$ that are algebraically closed as fields, as required in Proposition \ref{prop:descent}. The proof takes a universal differential field with its embedding property over $F$ as a parameter. It does not construct such a field. For a field generated by a fundamental matrix the inclusion follows directly, without this assumption.

Several intermediate arguments differ. For example, Lean proves nonconstancy of the rational function in \eqref{eq:distance-envelope} by comparing its numerator and denominator at $W=0$ and $W=1$. Section \ref{sec:observables} instead compares $W=0$ with the limit at infinity. Applying the theorem to a proposed expression still requires checking its operations and branch regularity along the endpoint lines.
