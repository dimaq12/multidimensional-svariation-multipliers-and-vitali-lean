# Functions of bounded s-variation in several variables

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/multidimensional_svariation_multipliers_and_vitali.pdf` by Dmitry Serikov.

## The question

C. Deng, E. Lorist and M. Veraar (arXiv:2601.04803) proved four multiplier theorems on the line for operator-valued symbols of bounded
`s`-variation (their Theorems 5.1-5.4) and asked, in Problem 3, for the analogues in `ℝ^d`.

For scalar symbols such theorems in `ℝ^d` are due to Q. Xu (Pacific J. Math. 176 (1996), 287-296) and, with weights satisfying the Muckenhoupt condition on rectangles, to S. Król (Math. Res. Lett. 21 (2014), 807-830, arXiv:1403.4477, Theorem C); together with the comparison of variations below, those theorems contain the scalar `L^p` statements of the paper, as well as the end points `p = s` and `s = 2`. What the paper adds is the case of operator-valued symbols, and the use of the variation over grids.

The repository contains the function-theoretic part in Lean. The multiplier theorems in `ℝ^d` are proved in the paper only; they use theorems from the literature which are not in Mathlib.

## Proved in Lean

The Vitali `s`-variation `vitaliVar` is the supremum, over all product grids, of the `ℓ^s`-norm of the mixed differences over the cells. The
Hardy-Krause norm `hkNorm` is the sum of these variations over all subsets of the variables. All functions take values in an arbitrary
normed space, and no regularity is assumed.

* `packing_log_bound`: for `N` non-overlapping boxes, not necessarily from a grid, the `ℓ^s`-norm of the mixed differences is at most
  `(2 (L + 1))^d` times the variation over grids, if `2 N ≤ 2^L`.
* `controlled_variation`: hence the `s'`-variation over arbitrary packings is finite for `s' > s`. For two variables and real functions this is a
  theorem of P. Friz and N. Victoir (2011).
* `hardyKrause_embedding`: for `1 ≤ s < τ`, every function of finite Hardy-Krause `s`-variation is an absolutely convergent series of step
  functions on product grids with values in the unit ball of `ℓ^τ`; the norm of the embedding depends only on `d`, `s`, `τ`.
* `hkNorm_le_gridAtomNorm`: conversely, the Hardy-Krause `τ`-variation norm is at most `3^d` times the atomic norm of exponent `τ`.
* `rBounded_range_of_hardyKrause`: if `X` has cotype `q`, `Y` has type `t`, `1/r = 1/t - 1/q` and `s < r`, an operator-valued function of
  finite Hardy-Krause `s`-variation has R-bounded range.
* `diagSymbol_line_variation`, `diagSymbol_not_multiplier`: for `d ≥ 2` there is a symbol with values in `{-1, 0, 1}` whose variation on every line
  parallel to an axis is at most `2`, and which is not a Fourier multiplier of `L^p(ℝ^d)` for any `1 ≤ p < ∞`, `p ≠ 2`.

## Proved in the paper only

* An inequality of Rubio de Francia type for product grids, by iteration of the one-dimensional inequality of Deng, Lorist and Veraar.
* Versions in `ℝ^d` of their Theorems 5.1-5.4, for weights satisfying the Muckenhoupt condition on rectangles. The analogue of Theorem 5.2 is given
  for a one-parameter decomposition of `ℝ^d` into rectangles, and for products of dyadic intervals if the spaces have Pisier's
  contraction property. In the theorems on Besov and Triebel-Lizorkin spaces the target space `Y` is an arbitrary Banach space.
* The facts on weights with respect to rectangles which are used (restriction to lines, extrapolation) are proved in the paper. The one-dimensional
  inequality of Rubio de Francia type, the Littlewood-Paley theorem in UMD spaces and Muckenhoupt's theorem are quoted.
* The remark that the summability condition is necessary in every dimension, by reduction to the case `d = 1`. It depends on the result of
  `bounded-svariation-multipliers-lean` (`v1.0.0`, `doi:10.5281/zenodo.25546656`).

Open: weights defined by cubes for `s > 1`, the end points `p = s`, an explicit constant for `d ≥ 2`, the optimal power of the logarithm.

## Layout

| Module | Contents |
| --- | --- |
| `BoxDifference` | mixed differences over boxes and their expansion |
| `GridVariation` | the Vitali variation over product grids |
| `Packing` | the logarithmic comparison of packings with grids |
| `Controlled` | variation over packings, reparametrisation |
| `Decomposition` | the atomic decomposition for functions vanishing on the lower faces |
| `HardyKrause` | the Hardy-Krause norm, the atomic norm and the two embeddings |
| `RBoundedRange` | type, cotype and R-boundedness of the range |
| `ShapiroSequence` | the Rudin-Shapiro sequence, `L^p`-means |
| `DiagonalMultiplier` | the symbol on the diagonal squares |

`AxiomAudit.lean` lists all declarations with their axioms (`propext`, `Classical.choice`, `Quot.sound`).

```
lake build
lake env lean AxiomAudit.lean
python3 scripts/declaration_inventory.py
python3 scripts/verify_multidim_svariation_multipliers.py
```

The last script (numpy) tests statements of Sections 2-5 and three elementary facts used in Section 6 (extension by zero, the partition, the product rule) numerically on small examples; each test is accompanied by a false variant which has to be rejected.

## Related code

The library uses Mathlib only (revision `fc4f59e`). [TauCeti](https://github.com/TauCetiProject/TauCeti) (revision `a6aa384`, 22 December 2026) contains the estimate for unions of R-bounded families under type and cotype (Hytönen, van Neerven, Veraar and Weis, Vol. II, Proposition 8.1.20; `RBounded/Union.lean`), the estimate for sums of families (`RBounded/Series.lean`), and the restriction of Fourier multipliers on `ℝ^d` to lattices (`Fourier/Multiplier/TorusRestriction.lean`). The first two are the two steps of the proof of Theorem 4.1, and the third contains the comparison of trigonometric polynomials in the proof of Theorem 5.1(ii). These files are not used here. Functions of bounded `s`-variation in several variables and the Rudin-Shapiro sequence do not occur there. The union estimate is also formalised in [rboundedness-union-geometry-and-dyadic-mihlin-lean](https://github.com/dimaq12/rboundedness-union-geometry-and-dyadic-mihlin-lean) (`v1.0.0`), and the Rudin-Shapiro polynomials and the test functions of Section 5, in one variable, in `bounded-svariation-multipliers-lean` (`v1.0.0`, `doi:10.5281/zenodo.25546656`).

License: Apache-2.0.
