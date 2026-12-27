# A short-scale conical incidence bound for the true first point of a chord

This proves the incidence estimate (14) needed in [joint-history.md](../geo_radial/joint-history.md) in dimensions five and six in the mass range specified below. We retain x as first point. Replacing x by a chord midpoint would entangle its marginal with the conditional displacement law.

## Statement and parameters

Put S=d/2, d=5 or 6. The source probability μ has ball exponent s>S down to R^{-1} and mass profile m, so at normalized depth v every occupied cell has mass R^{-m(v)+o(1)}, with uniform subpower losses. In using the argument it is sufficient to have the upper mass bound, the upper count R^{m(v)+o(1)}, and m(v)≤dv. Suppose the source scale is λ=R^{-a}, the final relative frequency K=R^g, with a,g positive, a+g≤1. Assume

```math
 g\le \frac{d-s}{s-1}a,\qquad
 m(v)\ge s(a+g)-(a+g-v)\quad(a\le v\le a+g).                         \tag{1}
```

Let the displacements z be bounded with arbitrary conditional law given x, and y a pin on a bounded, separated patch. Set r=|x−y|, e=(x−y)/r. Use the notations

```math
 u_*=\lambda^{-1}\left(e-\frac{x-\lambda z-y}{|x-\lambda z-y|}\right),
 \quad w=u_*/|u_*|,\quad n=P_{e^\perp}z/|P_{e^\perp}z|,\quad
 c=\lambda |u_*|/2 .
```

The incidence to be controlled is

```math
                  X(x')=w\cdot(x'-x)-c(|x'-y|-r).
```

Take the retained law σ of (x,z,y) dominated by the product of the source-displacement law and the pin law, possibly with an additional frequency label. Require |z·e|, |P_{e^\perp}z|≥η, where η=K^{-ε} with ε as small as desired relative to all fixed exponents. At each x,z assume the section in e has cap bound C η^{-C}h^u down to R^{-1} with u≥S, allowing subpower losses here and below. The marginal in x is dominated by μ. These assumptions refer to **unnormalized** sections. By (1) of spectrum.md with u≥S, s+u>d, and its local version (8), one may first remove a power-small mass of these triples so that

```math
 \mu\{z':|z'-x|\le D,\ |n\cdot(z'-x)|\le b\}
            \le W b D^{s-1}                                                   \tag{2}
```

for all K^{-1}≤b≤D≤C with W a fixed power of η^{-1} times R^{o(1)}. Indeed e↦n has two inverse branches with Lipschitz bound O(η^{-1}) up to a fixed constant by projecting z to n^\perp. Apply Markov and sum over dyadic b,D. Fixed and polynomial-in-η enlargements are allowed, using the ball bound if b>D. In what follows W may change by such factors.

On this retained set, for K^{-1}≤H≤D and D bounded above by a small fixed constant relative to the separation,

```math
            \iint_{|x'-x|\sim D} 1_{\{|X(x')|\le H\}}d\mu(x')d\sigma
                    \ \lesssim\ W H D^{s-1}.                               \tag{3}
```

All constants in powers of η below are independent of ε, chosen last. Multipliers of H bounded by W are harmless.

## Frequency reduction

Dominate the interval by H times a sum of O(1+log K) smooth Fourier bands at 1≤M≤K with kernels M ψ(M X), where ψ is Schwartz with smooth compact Fourier support away from zero, apart from one bounded low term. For instance start with a smooth nonnegative bandlimited majorant of 1_{[−1,1]} with spectrum in [−1,1] and use a dyadic partition; the rescaled band functions have uniform bounds. Insert a smooth cutoff to |x−x′|∼D. We bound **the absolute value after integration** of each band by W D^{s−1}. If M D≲1 the mass bound suffices. For any M, an exact identity is

```math
 w=c e+\sqrt{1-c^2}\, n,\qquad
 X(x')=\sqrt{1-c^2}\,n\cdot(x'-x)+O(\lambda D^2).
```

The first follows by computing the parallel and perpendicular parts of u_*. Consequently when MλD²≲1, (2) and rapid decay suffice, by summing enlarged intervals. The remaining case has

```math
 M=R^v,\quad v>a,\quad L=(M\lambda)^{-1/2}=R^{-b},\quad b=(v-a)/2,\quad
 q=(ML)^{-1}=\lambda L,\qquad L\lesssim D .
```

If D is not at least a sufficiently large fixed multiple of L, use the preceding estimate. We may assume D≫L. By (1), g<2a and hence λ≪L and q is a small power scale. These inequalities hold with a fixed exponent margin, so that η^{-C}λ≪1 for any of the fixed C used below.

Split x′ into grid cells at scale L, using dyadic rounding. For a cell with centre C write d₀=C−x, r_C=|C−y| and e_C=(C−y)/r_C. Only cells with |d₀|∼D matter. Restrict σ separately per cell to |X(C)|≤C₀L, with C₀ sufficiently large, calling this measure σ_C. Else |X(x′)|≳L throughout the cell, giving negligible error by Schwartz decay. We have

```math
             \sum_C \|\sigma_C\|\lesssim W R^{m(b)+o(1)} L D^{s-1}.        \tag{4}
```

For each triple, eligible cells lie in a slab of width O(L) through x with normal n, by the exact identity and λ≪L. Count these cells by (2) using the original class lower bound on occupied cells. If regularization used only the original pre-restriction cell lower bounds, impose (2) also with that original measure in place of the comparison μ. This is permitted when both input laws are subpower restrictions of the original law, by the proof of (8) in spectrum.md before restriction. Equivalently one may prune light cells first at all depths as in archive.md §1. In this latter route the final class has genuine mass comparability, and a subpower restriction of the original probability is still sufficient for the first-label cutoffs. All scales here can be rounded to O(log R) depths.

## The normal and the intercept together

Let

```math
 \theta=w-c e_C,\qquad \zeta=\theta/|\theta|,\qquad
 B=X(C)/(L|\theta|).
```

Here |θ| is comparable to one. The pushforward of σ_C to (ζ,B), a d-dimensional manifold of normalized hyperplanes, obeys

```math
                 \text{mass of any }q\text{-ball}
                   \ \lesssim\ W q^u\lambda D^{s+1}.                        \tag{5}
```

The point of retaining B is to avoid a second independent loss from the free radial pin parameter.

Split labels dyadically by J=max(L,|P_{e^\perp}d₀|), from L to O(D). For all labels in this group,

```math
 |\zeta-n|\lesssim\lambda J,\qquad
 L B=\zeta\cdot d_0 + \frac{c r}{|\theta|}(1-e\cdot e_C).                    \tag{6}
```

For the identity use e_C·d₀=r_C−r(e_C·e). The second term in (6) is O(λJ²). If a q-ball has any such label, choose one as reference. Every other x in this part of the ball lies within O(λJD) of the hyperplane through the reference x with normal the **reference n**. This follows by subtracting the two equations (6), using qD≤λJD and then changing the reference normal by O(λJ). All these x are within O(D) of each other. Thus their μ-mass is at most W λJ D^s by (2). The tolerance is at least a fixed multiple of K^{-1} since λL²=M^{-1}.

We show that at fixed x,z, the directions e supplying this q-ball are covered by at most W D/J caps of radius W q. If J=L, use (6) and the two inverse branches of e↦n directly. Otherwise separate the two choices of sign for z·e. For two labels of the same sign the inverse bound gives first |e−e′|≲η^{-C}λJ. On the relevant set the quantities in (6), as functions of (e,r) with x,z fixed, have the following properties:

```math
\begin{split}
 &|\partial_r(\zeta-n)|\lesssim \eta^{-C}\lambda J,\qquad
   |\partial_e(\zeta-n)|\lesssim \eta^{-C}\lambda,\\
 &F(e,r)=\frac{cr}{\lambda|\theta|}(1-e\cdot e_C),\\
 &-\partial_r F\gtrsim\eta^C J^2,\qquad
   |\partial_e F|\lesssim\eta^{-C}D J .
\end{split}                                                              \tag{7}
```

For clarity, e_C is the normalization of r e+d₀, and the norm of its difference from e is O(J) for r in the entire fixed radial range. Also c r/(λ|θ|)=|P_{e^\perp}z|/2+O(η^{-C}λ) with the same bound for derivatives of the error, by smooth expansion. The derivative of 1−e·e_C in r is −|P_{e^\perp}d₀|²/r_C³. Its angular derivative is O(DJ) by writing 1−e·e_C as |P_{e^\perp}d₀|² divided by r_C(r_C+r+e·d₀). The first line of (7) follows from θ=√(1−c²)n+c(e−e_C). These estimates hold on the short arcs joining the two possible e values on this branch, because their separation is O(η^{-C}λJ) and the transverse length is comparable to J.

The intercept condition in (6) implies the two F-values differ by O(qD/λ)=O(LD). In the last estimate of (7) the error from changing e is at most O(η^{-C}λD J²), negligible compared with LD. Consequently all r in the branch occupy an interval of length O(η^{-C}LD/J²). Divide this interval into O(η^{-C}D/J) pieces of length L/J. On one piece the first line of (7) and the inverse bound for n give |e−e′|≲η^{-C}q, absorbing the angular error with coefficient η^{-C}λ. This proves the covering assertion. Applying the angular cap bound costs at most W(D/J)q^u for every fixed x,z. Multiplying by the preceding μ-mass and summing dyadic J gives (5).

## Fourier estimate

For each cell set Z=(x′−C)/L and let μ_C be the **unnormalized** cell law in Z. With m₀=ML=1/q,

```math
              M X(x')=m_0|\theta|(B+\zeta\cdot Z)+O(1).
```

The remainder has bounded Z derivatives of all fixed orders because MλL²=1, and only the norm term is nonlinear in x′. Fourier inversion of ψ and the change of radial frequency by |θ| give the phase m₀τ(B+ζ·Z) on a fixed compact annulus in τ. The cutoff at D and the exponential of the Taylor remainder have uniformly bounded derivatives in Z and τ. Fourier series in Z after a fixed cutoff give summably many terms with source factors exp(i k·Z) for a fixed rescaled periodicity and coefficients with uniformly bounded τ derivatives. All estimates may be taken uniform in these source factors by domination of their measures by μ_C.

For each term write the resulting function of normalized parameters, after extracting L^{-1}, as

```math
 V_C(\zeta,B)=m_0\int e^{im_0\tau B}
      \widehat{\mu_{C,k}}(-m_0\tau\zeta)\,b(\tau)\,d\tau.
```

The remaining b may depend on the triple. Expand it in a Fourier series in τ on a fixed annular interval with an extra fixed smooth cutoff. Its absolute coefficients are dominated by a common summable sequence; each multiplier of modulus one in τ gives the same L² bound. This separates the triple dependence before integration against σ_C. The angular and B derivatives of the phase are O(m₀) and satisfy the usual higher-order bounds, independently of the Fourier index if its τ factor is left inside the integral. Hence after a smooth parameter cutoff the portion of V_C at frequencies beyond a sufficiently large multiple of m₀ in these variables is O_T(m₀^{-T})‖μ_C‖ for every T by integration by parts in the parameters. Polar coordinates, Plancherel in B and the smooth Fourier ball estimate give

```math
 \|V_C\|_2^2\lesssim m_0^{1-d}\int_{|\xi|\lesssim m_0}
              |\widehat{\mu_{C,k}}(\xi)|^2d\xi
   \lesssim m_0 R^{-m(v)+o(1)}\|\mu_C\|.
```

Indeed an m₀^{-1}-ball in Z corresponds to a ball of radius O(1/M) in physical coordinates. By Cauchy–Schwarz and reproduction at frequency O(m₀), first within each cell and then over cells, the square of the band bound is at most

```math
 \begin{split}
  W L^{-2}\left(\sum_C\|\sigma_C\|\right)
            m_0^d q^u\lambda D^{s+1}
             \left(\sum_C m_0 R^{-m(v)+o(1)}\|\mu_C\|\right)
  &\lesssim W D^{2s} R^{\,2b+(d-u)(v-b)+m(b)-m(v)+o(1)}.                  \tag{8}
 \end{split}
```

All negligible errors can be made smaller than any required power of R since m₀≥R^a.

Finally b≤(g−a)/2≤a/[2(S−1)], m(b)≤d b, and m(v)≥S v+(S−1)a by (1). Hence the exponent in (8) is bounded above, before subpower errors, by

```math
               (S+2)b-(S-1)a\le0
                  \qquad(S=5/2\ \text{or}\ 3).
```

The strict Frostman gap allows fixed small slack. This proves (3) since the band sum is logarithmic. The only additional discard is the first-label exceptional set in (2), which may be handled at the same place as the angular and hyperplane cuts in high-max.md §3, before the smooth pin integral, by the same small conditional acceptance threshold. No cutoff on the second source label is inserted into the oscillatory integral. □
