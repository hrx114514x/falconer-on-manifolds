# The Falconer distance problem on manifolds

[中文推导](riem/argument-zh.md) · [Local argument](riem/main.md) · [Critical dimension](riem/critical.md) · [Global argument](riem/smooth-global.md)

**Research manuscript · 27 December 2026**

How large must a set be for its geodesic distances to occupy a positive length on the real line? This manuscript develops a proof of the Riemannian case posed by [Burstein, Iosevich and Yavicoli, §1.8, p. 18](https://arxiv.org/pdf/2611.14867v1#page=18).

For a compact set $E$ in a smooth $d$-dimensional Riemannian manifold, $d\ge 2$, let

$$
\Delta_D(E)=\{D(x,y)\mid x,y\in E\},
\qquad a=\dim_{\mathrm H}E,
$$

where $D$ is the geodesic distance. The two main statements concern different notions of size.

| Dimension of the source | Conclusion for its distance set |
| --- | --- |
| $a>d/2$ | Positive Lebesgue measure |
| $a=d/2$ | Hausdorff dimension one |
| $(d-1)/2<a<d/2$ | Hausdorff dimension at least $2a-d+1$ |

The proof uses a common parameter for the geodesic at both endpoints. The stationary values then recover actual geodesic distances, so the same argument can run again on smaller spatial scales.

## Reading the proof

1. [Local reduction](riem/main.md) separates diffuse measures from measures supported on smooth patches.
2. [Curved plate removal](riem/plates.md) and [radial projections](geo_radial/radial.md) control the concentration of directions at both endpoints.
3. [Eikonal transfer](geo_eikonal/geodesic.md) gives the oscillatory estimates. The [critical case](riem/critical.md) changes the energy normalization and compares successive frequency blocks.
4. For two separated sets on a complete connected manifold, [long geodesic branches](riem/long-branches.md) handle nonconjugate endpoints. The other branch uses [symplectic rank](riem/conjugate-pins.md), [smooth approximations](riem/flat-conjugate.md) and [selection across scales](riem/smooth-global.md).

## Further questions

- [Pinned distances](riem/pins.md) fix one endpoint. The manuscript studies Fourier dimension in Euclidean space and [positive length for pins on hypersurfaces](riem/hypersurface-pins.md), including the [first-derivative version](riem/c1-rank.md).
- [Endpoint perturbations](riem/unit-metric.md) lead to a [planar counterexample at the threshold](riem/planar-failure.md).
- [Scalar projections of graph lengths](riem/scalar-graphs.md) extend to [configurations with prescribed vertices](riem/global-graphs.md).

## 中文摘要

设 $E$ 是 $d$ 维光滑黎曼流形上的紧集。本文研究两点沿流形的最短距离能取到哪些值。当 $E$ 的豪斯多夫维数超过 $d/2$ 时，距离集有正长度。恰好达到 $d/2$ 时，距离集的豪斯多夫维数为 1。

[中文推导](riem/argument-zh.md)从测地线两端的共同参数讲起，依次讨论局部估计、临界维数和相距任意远的两个集合。固定一个端点的问题见[定点估计](riem/pins.md)。

## Lean development

Lean 4.19.0 checks the compact Riemannian positive-length endpoint at the
strict half-dimension threshold. The declaration is
`Falconer.intrinsic_falconer_actual_finrank`.
See [the precise scope, reproduction and review instructions](FORMALIZATION.md).
The stronger Finsler, pinned, Besov and arbitrary-product distance-measure
claims are not asserted as checked. Independent statement review remains open.

## References

The local argument builds on [Ren's radial projection theorem](https://arxiv.org/pdf/2309.04097#page=5), the [Euclidean Falconer manuscript](https://github.com/openai/math/tree/main/preprints/The-Falconer-distance-conjecture-in-all-dimensions-September-23-2026), [Burstein, Iosevich and Yavicoli](https://arxiv.org/abs/2611.14867) and [Wang's work at the critical dimension](https://hexagonmath.org/2612.08524v1).
