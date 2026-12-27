# Positive length on global smooth branches by coherent finite selection

This argument upgrades [flat-conjugate.md](flat-conjugate.md) in the strict exponent range. The new step is to impose **successive agreement of the scalar values**, while allowing the identity of the chosen approximate geodesic to change. Polynomial sign counts let us do this with a small loss in the mixed rank estimate.

**Claim.** For a complete connected smooth Riemannian manifold of dimension d≥2, or a complete smooth off-zero strongly convex reversible Finsler manifold, let μ,ν be finite laws of positive local ball exponents s,t. For any fixed corank c≥1 with s+t>d+1−c, the pinned distance law from the part admitting a minimizing branch of corank c is absolutely continuous for ν-almost every pin. In particular:

* For s,t>d/2 the distribution of distances between the **whole** two laws is absolutely continuous, with no common chart or small-diameter restriction. Use [long-branches.md](long-branches.md) for nonconjugate pairs and Fubini on the conjugate part.
* If the pin law is carried by countably many C¹ hypersurfaces, s+t>d suffices for absolute continuity of the entire pinned law almost everywhere by [conjugate-pins.md §4](conjugate-pins.md). In particular on each such hypersurface the global exceptional set for a compact source of dimension a>1 has dimension at most d−a.
* The at-threshold dimension assertions remain as in flat-conjugate.md. This argument does not prove the unqualified pinned positive length conjecture for general source and pin laws. The part of the general problem away from conjugacies remains.

## 1. A sign-pattern approximation lemma

Let X,Y be bounded Borel sets with finite probability laws α,β; X lies in ℝ^d. A finite-valued Borel label L(x,y) taking ≤q values is obtained by a fixed decision from signs (including zeros) of M functions which for each y are polynomials in x of degree ≤J. The decision may depend on y. For every 0<λ<1 there is a label constant on at most

```math
                         C_{d,J} q (1+M/\lambda)^{2d}
```

disjoint measurable rectangles agreeing with L outside mass ≤λ. The exponent does not depend on J.

For the proof use the bound O_{d,J}((1+k)^d) on sign patterns of k polynomials in d variables of degree at most J, including equalities, from [Basu, Pollack and Roy](https://arxiv.org/abs/math/0603256). Consider columns y₁,…,y_n sampled independently from β. If A different x-rows are pairwise separated by more than λ in β-probability of label disagreement, take n=ceil(3 log(2A)/λ). With positive probability all sampled words differ, by the union bound over pairs. Their number is at most C_{d,J}(1+nM)^d by the sign count. Thus A≤C′_{d,J}(1+M/λ)^{2d}, using (1+log(2A))^d≤C_d√A. A greedy maximal separated family is finite. Assign each x to its first representative within λ by the Borel disagreement integrals. For each representative partition Y by its labels. This proves the lemma. The same proof allows arbitrary piecewise polynomial tests with the pieces themselves selected by the listed signs.

## 2. Defining the scalar approximants

Take one small compact initial-data piece from §§1–2 of flat-conjugate.md, with endpoint image P and its fixed rank minor. Work on one product of anchored sections X×Y from §3 there and use the restricted laws, normalized if positive. The eventual target for this piece is only P∩(X×Y). In particular **do not multiply by the characteristic function of P** in a Fourier estimate. Write d₀(x,y)=D(x,y)^2/2 and B=2^N. Choose a small fixed δ>0 depending on the strict exponent gap. Let h_i be a grid of spacing ≤B^{-δ} in the auxiliary parameters of that piece, with O(B^{2dδ}) grid points and all evaluations in fixed enlarged boxes. Write X_i,Y_i,H_i for the lifted functions in flat-conjugate.md §2, evaluated at the selected coordinates z(x), w(y) and h_i. These functions are smooth in x,y with all fixed derivative bounds independent of i,N. S_i is the corrected action

```math
             S_i=H_i+Q_i\cdot(x-X_i)-p_i\cdot(y-Y_i).
```

All candidate data are genuine unit-time trajectories between X_i,Y_i, even if those data do not belong to the critical locus or are not minimizing.

On a common ambient grid in x,y of mesh B^{-δ}, replace the functions X_i,Y_i,H_i by Taylor polynomials of degree J with δ(J+1)>6. Use half-open boxes. Denote these piecewise polynomials by tildes; their uniform errors are ≤B^{-5} for all large N. Accept an index i if **all coordinate differences** of x−X̃_i and y−Ỹ_i have absolute value ≤B^{-3}. Among accepted indices choose the least value of H̃_i, breaking ties by first index. Call it hval_N and denote the selected index by i_N. With none accepted declare failure.

For all large N these rules have three properties, with constants uniform on the fixed product.

1. On P a candidate exists. Use a realizing initial datum, round only its h coordinates and use the flat Taylor estimate of flat-conjugate.md. The actual errors in L and H are O_J(B^{-δ(J+1)}) after increasing the fixed Taylor order if necessary. At the original datum H=d₀.
2. Every accepted candidate satisfies d₀≤H̃_i+C B^{-3}. Indeed its endpoint errors are O(B^{-3}) and the distance between its endpoints is at most its geodesic length √(2H_i). The metric is locally Lipschitz in both endpoint charts, and the lengths are bounded. Thus on P the minimum obeys |hval_N−d₀|≤C B^{-3}. No regularity of a global minimizing selector is assumed.
3. Everywhere an index is selected, |S_{i_N}−hval_N|≤C B^{-3} by the two correction terms. On that set the functions need not approximate the true distance if the pair is outside P.

Take N₀ sufficiently large. Let Γ_N consist of pairs with success at every j=N₀,…,N and

```math
               |hval_j-hval_{j-1}|\le 2^{-2j}\qquad(N_0<j\le N).
```

Increase N₀ so that these decreasing relations all contain P on the chosen product, by property 2. On Γ_∞ the selected scalars converge uniformly to a bounded limit hval_∞ which agrees with d₀ on P. It is immaterial what limit occurs elsewhere.

## 3. A power-small bandpass

Let the label at N be zero off Γ_N and i_N on it, starting indices at one. At fixed y it is determined by at most B^{C_d δ+o(1)} polynomial signs in x of degree bounded by J. Indeed list the grid membership comparisons, acceptance tests and pairwise value comparisons at all levels, together with the two inequalities for all possible pairs of successive winning values. There are polynomially many in the numbers of boxes and labels, summed over O(N) levels. One can list the comparisons for all box choices without any optimization. The constant in the exponent is independent of J. The operations combining their signs are Boolean decisions, with no enumeration of paths of winning labels. This last point keeps the count singly exponential in δN.

Apply §1 with λ=B^{-δ}. The resulting approximate label is constant on B^{C'_d δ+o(1)} disjoint rectangles, with product disagreement mass ≤B^{-δ}. Over the nonzero rectangles use the corresponding smooth phase S_i. On correctly labelled pairs its difference from hval_N is O(B^{-3}). No estimate of this difference is needed on wrongly labelled pairs.

Let λ_{y,N} be the pushforward by hval_N of the source restricted to the Γ_N section. For any smooth dyadic bandpass Ψ_B on the scalar line with frequencies comparable to B we claim

```math
                      \int\|\Psi_B*\lambda_{y,N}\|_1\,d\nu(y)
                               \lesssim B^{-\gamma}                     \tag{1}
```

for some γ>0. All normalizations here refer to the fixed anchored product. Replacing the label by the rectangular approximation and the scalar by S_i costs O(B^{-δ}+B^{-2}) in this norm, by the uniform L¹ bound on the kernel and its derivative L¹ bound O(B). These bounds hold for any fixed rescaled Schwartz bandpass.

Within every such rectangle use the two independent anchored graph covers of flat-conjugate.md §3 at frequency B, assigning points to their first graph as there. Passing to the moved points costs O_δ(B^{-2}) in the same norm by smoothness of S_i. The rectangle and graph partitions involve only marginal restrictions. Each resulting product of laws in m and l coordinates has the required s,t bounds down to scale B^{-1} with the original constants up to a fixed factor. On all these products the mixed rank (2) there holds with a uniform minor and smooth bounds, since all three grid label families stay in the chosen small boxes. Thus the **single-shell** estimate of §4 there, before summing lower frequencies, is O(B^{d+1−c−s−t}) in squared L² averaged over pins. Cauchy–Schwarz on a fixed bounded enlargement of the range and the Schwartz tails outside it give an averaged L¹ bandpass bound O(B^{(d+1−c−s−t)/2}) per product. The total number of products is B^{C''_d δ+o(1)}; use the triangle inequality. First choose δ so small that C''_d δ<(s+t−d−1+c)/4, then the finite Taylor order J. This gives (1).

## 4. Passing to a positive limit

Take a smooth low-pass P_N at frequency 2^N, equal to one on a fixed inner frequency interval after scaling. The increments of P_N*λ_{y,N} split into

```math
   (P_N-P_{N-1})*\lambda_{y,N}
       +P_{N-1}*(\lambda_{y,N}-\lambda_{y,N-1}).
```

The first terms sum in L¹(dν dt) by (1). The second sum there too: the removed mass telescopes by nesting of Γ_N, and on retained pairs the scalar moves by at most 2^{-2N}, costing O(2^{-N}) by the derivative bound on P_{N−1}. The limit therefore has a density in the joint pin and scalar measure dν dt. By dominated convergence against continuous tests the limit is precisely the family of images on Γ_∞ under hval_∞. Equivalently the increments sum in scalar L¹ for almost every pin, and the weak limit there identifies that same image.

The true squared-distance image on P is a positive submeasure of this last one, by properties 1–2. Thus it too is absolutely continuous almost surely. The change from squared action to distance is smooth on separated patches. Take the countable anchor products, rank patches and endpoint charts of flat-conjugate.md, then the union over coranks. This proves the claim. □

The smooth global proof uses the local Falconer transfer only for nonconjugate pairs without restrictions on the pin geometry. The separate positive-length proof here for conjugate branches instead uses the symplectic rank calculation, flat graph covers, sign counts and the successive agreement test.
