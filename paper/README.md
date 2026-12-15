# Gaussian Fisher–Rao endpoint formulas

Read the [paper (PDF)](manuscript.pdf). Section 4 uses [two field copies](../formalization/FieldCopies.md) to handle strongly normal extensions. The [proof note](../NO_GO.md) retains the alternative argument using a torsor.

Theorem 1.1 gives the local obstruction for midpoint and distance. Proposition 3.1 treats observations at two fixed arc lengths. Corollary 1.2 states the consequence for formulas valid for every pair in each dimension $d\geq 2$. Definition 1.3 specifies the allowed operations and the regularity required on endpoint lines.

Corollary 4.7 gives the exact differential order of the distance on the bivariate family (1.1). With $t$ the first target variance, $f(t)=d_{\mathrm F}(p,q_t)$ and $f'$ are algebraically independent over $\mathbb C(t)$, while $f''$ is algebraic over $\mathbb C(t,f,f')$. [Lean proof](../formalization/GaussianEndpoint/DistanceOrder.lean)

Appendix A gives a [scalar counterexample](midpoint-counterexample.tex) to the proposed midpoint and subdivision algorithms in [Nielsen (2024)](https://arxiv.org/abs/2307.10644v3). The [Lean proof](../formalization/GaussianEndpoint/Nielsen.lean) checks the projected point and the strict relative error bound.

[Appendix B](verification.tex) describes the scope of formal verification. The [Lean certificate index](../formalization/README.md#correspondence-with-the-manuscript) maps the statements to their proofs.

Edit the introduction, theorem statement, and discussion in [manuscript.md](manuscript.md). The proof sections have native LaTeX sources for the [bivariate endpoint condition](bivariate-family.tex), [midpoint and distance](endpoint-observables.tex), and [differential algebra](differential-algebra.tex). Bibliographic records are in [references.bib](references.bib).

From this directory, regenerate the LaTeX entry point with Pandoc and build the paper with a TeX distribution that includes BibTeX and latexmk.

```sh
pandoc manuscript.md --standalone --natbib -o manuscript.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build manuscript.tex
cp build/manuscript.pdf manuscript.pdf
```

The supplied [manuscript.tex](manuscript.tex) also builds directly with latexmk using the three proof sections, both appendices and the bibliography.

With Tectonic, use the same Pandoc command and then run the following from this directory.

```sh
mkdir -p build
tectonic --outdir build manuscript.tex
cp build/manuscript.pdf manuscript.pdf
```
