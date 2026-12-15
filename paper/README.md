# Gaussian Fisher–Rao endpoint formulas

Read the [paper (PDF)](manuscript.pdf). Section 4 uses [two field copies](../formalization/FieldCopies.md) to handle strongly normal extensions. The [proof note](../NO_GO.md) retains the alternative argument using a torsor.

Definition 1.2 specifies the allowed operations and the regularity required on endpoint lines. Section 5 distinguishes the mathematical conclusions from their formal verification. The [Lean certificate index](../formalization/README.md) links individual statements to proofs.

Edit the introduction, theorem statement, and discussion in [manuscript.md](manuscript.md). The proof sections have native LaTeX sources for the [bivariate endpoint condition](bivariate-family.tex), [midpoint and distance](endpoint-observables.tex), and [differential algebra](differential-algebra.tex). Bibliographic records are in [references.bib](references.bib).

From this directory, regenerate the LaTeX entry point with Pandoc and build the paper with a TeX distribution that includes BibTeX and latexmk.

```sh
pandoc manuscript.md --standalone --natbib -o manuscript.tex
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build manuscript.tex
cp build/manuscript.pdf manuscript.pdf
```

The supplied [manuscript.tex](manuscript.tex) also builds directly with latexmk using the three section files and the bibliography.

With Tectonic, use the same Pandoc command and then run the following from this directory.

```sh
mkdir -p build
tectonic --outdir build manuscript.tex
cp build/manuscript.pdf manuscript.pdf
```
