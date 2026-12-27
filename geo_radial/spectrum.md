# Frequency collision estimate and the positive-source-slope test

Work first in Euclidean dimension three, and more generally in dimension $d\ge3$ under the additional angular plate hypothesis below. Let $\mu$ (positions $x$) and $\nu$ (positions $y$) be the two selected class probabilities in [maximal.md](../riem/maximal.md), supported on separated compact patches. Write $e=e(x,y)=(x-y)/|x-y|$. On the good relation $G$ from that argument suppose for each $x$ the section of $\nu$ seen in $e$ has a $u$-cap bound from radius $1$ down to $R^{-1}$, with loss $R^{o(1)}$. We also use a bound $R^{o(1)}r^\kappa$ about every linear hyperplane, with a fixed $\kappa>0$. In dimension three this is automatic for $u>1$, by covering a great circle by $O(1/r)$ caps. Suppose $\mu$ has $s$-ball loss $R^{o(1)}$ down to $1/R$ and $s+u>d$. The law $\nu$ can carry a further frequency label $\rho\in[1,2]$. The notation for the profile slopes and coarse cells is from [maximal.md](../riem/maximal.md).

## 1. A variable-direction incidence bound

Let $1\ll K\le R$ be a fixed positive power of $R$. Let $\xi_x$ be arbitrary angular subprobabilities, depending measurably on $x$, such that

```math
 \xi_x(B(w,r))\le L r^u,\qquad K^{-1}\le r\le1.
```

Then, for $\mu(B(x,r))\le C r^s$ at these scales,

```math
 \int d\mu(x)\int d\xi_x(w)\int d\mu(x')\,
   1_{\{|w\cdot(x-x')|\le C_0/K\}}\ \lesssim\ C L/K.             \tag{1}
```

Importantly $x'$ is an unrestricted independent sample. The kernel exponent in this estimate is $s+u>d$. It does not require a radial estimate at $x$ for $x'$.

Here is the proof, a dual version of [line-energy.md](line-energy.md). In small smooth sphere charts form measures on $(w,b)$, the latter coordinate scalar, by

```math
 \lambda=\int dw\int d\mu(x)\,\delta_{(w,w\cdot x)},\qquad
 \sigma=\int d\mu(x)\int d\xi_x(w)\,\delta_{(w,w\cdot x)}.
```

In $\lambda$ use a slightly enlarged chart with fixed smooth cutoff, positive throughout a neighbourhood of the chart for $\sigma$. Put $U_r(w,b)=r^{-1}\mu\{z:|w\cdot z-b|\le C_1 r\}$ with $C_1$ large. For $K^{-1}\le r\le1$ and $z=(w,b)$,

```math
 \sigma(B(z,r))\lesssim L r^{u+1} U_r(z),\qquad
 U_r(z)\lesssim (P_r*\lambda)(z)\quad(z\in{\rm supp}\,\sigma).
```

The first bound follows by restricting the positions to the enlarged slab first and then using the angular cap bound. For the second bound use a nonnegative bandlimited Schwartz approximate identity positive on a sufficiently large multiple of its scale and vary $w$ by at most a fixed small multiple of $r$.

Put $D=1+\sup_{K^{-1}\le r\le1}\int U_r\,d\sigma$. For dyadic $1\le M\lesssim K$, the previous ball estimate and dyadic summation in the squared convolution kernel give

```math
 \|\operatorname{Low}_M\sigma\|_2^2\lesssim L M^{d-1-u}D,
 \qquad
 \|\operatorname{Band}_M\lambda\|_2^2\lesssim C M^{1-s}.
```

Here the low-pass and bandpass are fixed smooth multipliers scaled to $M$. For the second estimate, where the frequency dual to $b$ is much smaller than the angular frequency, integrate by parts in $w$ to arbitrary order. Else use Plancherel in the angular variables and polar coordinates in the spatial Fourier variable to bound by $O(M^{1-d})\int_{|\zeta|\le C'M}|\widehat\mu(\zeta)|^2\,d\zeta$. The latter integral is $O(C M^{d-s})$ by the ball bound and a smooth majorant. Fixed multiples of the limiting frequency are harmless. Pair the band decomposition of $P_r*\lambda$ with $\sigma$, inserting the corresponding low-pass equal to one on each band. Therefore

```math
 D\lesssim 1+\sqrt{C L D}\sum_{1\le M\lesssim K\ {\rm dyadic}} M^{(d-s-u)/2}.
```

The exponent is negative, so $D\lesssim CL$ (take $C,L\ge1$). This proves (1).

## 2. Collisions of the frequency vector

At source position $x$ let $a$ have an arbitrary conditional probability $\tau_x$ in a fixed bounded ball of $\mathbb R^d$, with ball bound $L_a r^\alpha$ at radii $K^{-1}\le r\le1$, where $\alpha>0$. Given $x$, the sample $a$ is independent of the pin label. For a pin $(y,\rho)$ put

```math
 Z_{y,\rho}(x,a)=\left(-\frac{\rho}{|x-y|}P_{e^\perp}a,\ e\cdot a\right)\in\mathbb R^{d+1}.
```

The first $d$ coordinates can also be used by themselves. Fix $\epsilon>0$ small and retain triples on $G$ with

```math
 |a|\ge K^{-\epsilon},\qquad |e\cdot a|\ge K^{-\epsilon}|a|,
 \qquad |P_{e^\perp}a|\ge K^{-\epsilon}|a|.                       \tag{2}
```

The loss on $G$ is at most $O(L_a K^{-\alpha\epsilon})+R^{o(1)}O(K^{-\epsilon\min(u,\kappa)})$ by the cap and plate hypotheses. For each pin let $\sigma_{y,\rho}$ denote the subprobability law of $Z_{y,\rho}$ on the retained triples under $d\mu(x)d\tau_x(a)$. Then

```math
 \int\sum_{\text{mesh }K^{-1}\text{ boxes }Q}
       \sigma_{y,\rho}(Q)^2\,d\nu(y,\rho)
 \ \lesssim\ L_a K^{-1-\alpha+O_d(\epsilon)}R^{o(1)} .              \tag{3}
```


Indeed fix a retained triple and consider a second independent $x',a'$ yielding a vector in the same box. For each $x'$ the map $a'\mapsto Z_{y,\rho}(x',a')$ is linear with a uniformly bounded inverse on its image, since it retains the tangent and normal components. Thus the possible $a'$ have probability $O(L_a K^{-\alpha})$. Moreover the first vector component of $Z_{y,\rho}(x',a')$ is orthogonal to $x'-y$. Consequently

```math
 |w\cdot(x-x')|\lesssim K^{-1+2\epsilon},\qquad
 w=\frac{P_{e^\perp}a}{|P_{e^\perp}a|}.
```

For fixed $x,a$ the map $e\mapsto w$ has two inverse branches there with Lipschitz constant $O(K^\epsilon)$. In fact $e$ is the signed normalization of $P_{w^\perp}a$, whose length is $|e\cdot a|$. Pushing the restricted pin angular law to $w$ and averaging over $a$ therefore gives the bound in (1) with $L\lesssim R^{o(1)}K^{O_d(\epsilon)}$. Apply (1) with scale comparable to $K^{1-2\epsilon}$. This proves (3), with no exceptions depending on the two source labels jointly. When only the first $d$ coordinates are kept in $Z$, the same proof without the $a'$-mass estimate gives

```math
                   \int\sum_Q\sigma_{y,\rho}(Q)^2\,d\nu
                   \lesssim K^{-1+O_d(\epsilon)}R^{o(1)}.            \tag{4}
```

All these estimates persist if the frequencies are perturbed by $O(1/K)$, by bounded overlap.

## 3. Consequence for the slope test

Assume the contradiction sequence of maximal.md §1. At a typical complementary depth $c\in(0,1)$ let $\alpha=m'(1-c)>0$ and $\beta=H'(c)$ with $H(c)=M(c,c)$. Then

```math
                         \alpha+\beta\le d.                        \tag{5}
```

For clarity we give the argument, including the issue of weights on the bad pairs. Suppose $\alpha+\beta>d$. Choose $\epsilon$ small relative to this gap, $\alpha$, $\kappa$ and the fixed dimension. Take $h>0$ small, $a_0=1-c-h$, $K=R^h$ with $h<\min(a_0,c)/2$. Partition $x$ into cells $Q$ of depth $a_0$, and $(y,\rho)$ into joint cells $P$ of depths $(c,c)$. The normalized laws in nonlight $Q,P$ after rescaling to bounded sets have ball exponents $\alpha,\beta$ respectively at all scales from one to $1/K$, with losses $K^\lambda$ for any fixed $\lambda>0$ chosen much smaller than $\epsilon$ and $\epsilon\min(\alpha,\kappa)$. Choose $h$ sufficiently small after that choice. This follows by differentiability over $[1-c-h,1-c]$ and $[c,c+h]$, and excluding parents of mass below $R^{-m(a_0)}K^{-\lambda/3}$ and $R^{-H(c)}K^{-\lambda/3}$ respectively, of total mass $O(K^{-\lambda/3+o(1)})$. The remaining errors in the normalized log masses can be made smaller than $\lambda h/3$.

In $Q\times P$, after removing phases depending on one factor alone, the phase is

```math
 K X\cdot L_{Q,P}(Y,T)+O(K(R^{-a_0}+R^{-c})),
```

with $X=R^{a_0}(x-x_Q)$ and $(Y,T)=R^c((y,\rho)-(y_P,\rho_P))$. The transpose $L_{Q,P}^T X$ is exactly the vector of §2 evaluated at the centres and displacement $X$, by the mixed derivatives of $\rho|x-y|$. Cauchy–Schwarz in the pin factor and expansion leave two source samples in $Q$ with displacement $a=X-X'$. For fixed $x$ this has the required $\tau_x$ bound, coming from the second independent point in the same cell. Writing $\eta_P$ for the normalized rescaled pin law, the squared absolute rectangle integral is bounded, up to power errors, by

```math
            \mathbb E_{X,X'}|\widehat\eta_P(K L_{Q,P}^T(X-X'))|.
 \tag{6}
```

In particular the pin weight including all pin-only phases is absent. The source factors vanish upon taking the absolute upper bound. This uses Cauchy only in the indicated order.

To avoid losing a power on the complement of $G$, one can argue more directly with the retained triple condition. In each rectangle remove $x$ for which the conditional probability of $G$ in $P$ is less than $K^{-\lambda'}$, with $\lambda'>0$ tiny compared with $\lambda$. This costs at most the original mass outside $G$ plus $K^{-\lambda'}$ on $G$. It leaves a source-only cutoff in each rectangle. Restrict **both** source samples in (6) to this cutoff, without renormalization. When averaging a nonnegative expression constant on $P$ one may now insert $1_G(x,y)$ at a cost $K^{\lambda'}$ by averaging over the original conditional pin law in $P$. The signs and original pin multipliers are not present here. In particular the discarded portion of (2) still costs a power, and the centres in $Z$ may be replaced by the actual pair up to $o(1/K)$.

For each nonlight $P$, the spectrum $|\widehat\eta_P(Kz)|>K^{-\gamma_0}$ in a fixed bounded region of the $z$ variable meets at most

```math
                 O(K^{d+1-\beta+\lambda+2\gamma_0})
```

mesh boxes of width $K^{-1}$. Indeed the squared Fourier integral on a ball of radius $O(K)$ is $O(K^{d+1-\beta+\lambda})$ by the ball bound. Reproduction by a Schwartz convolution in frequency, valid by spatial support, bounds the sum of squared suprema over frequency unit boxes by the same order, by Cauchy–Schwarz and rapid tails. The same bound permits any fixed enlargement of the spectrum by $O(1/K)$. For a fixed actual pin its spectrum depends on $P$ alone, not on $Q$. By Cauchy–Schwarz over the boxes, then in the pin variable, the average retained frequency mass hitting this spectrum is at most

```math
        O\left(K^{(d-\alpha-\beta+2\lambda+2\gamma_0+O_d(\epsilon))/2+o(1)}\right)
```

by (3). Choose $\gamma_0>0$ small relative to the gap and $\lambda'$ smaller still. The remaining frequencies cost $K^{-\gamma_0}$. Thus the averaged right side of (6) has a fixed power saving even after the insertion cost. Cauchy–Schwarz over the rectangles proves the contradiction required by maximal.md. This proves (5).


## 4. The history estimate for $j>c/2$

Suppose $A(c)=m'(1-c)>0$. For every $c/2<j<c$ we claim

```math
                         H(c)\le M(j,c)+(d-1)(c-j).                \tag{7}
```

If this fails, choose $p>d-1$ and a new $j$ by minimizing $M(z,c)-p z$ on the original $[j,c]$ as in [max-three.md](max-three.md), so that $M(z,c)-M(j,c)\ge p(z-j)$ for every $j\le z\le c$. We also need $j>2c-1$ for the simple expansion, so the direct argument applies to $j>\max(c/2,2c-1)$.

Use the same $x$-cells of depth $a_0=1-c$ as in the history test of that note, and joint cells $P$ of depths $(j,c)$. Write $K_0=R^{c-j}$, and $K=R^h$ with $h$ small enough that $h<\min(a_0,c-j,j)/3$. The pin spatial marginal in each nonlight $P$ after spatial scaling by $R^j$ satisfies the $p$-ball bound to scale $1/K_0$ with $K^\lambda$ loss; the source conditional bound is at exponent $A(c)>0$ down to $K^{-1}$ only, with the same loss. Expand first in the source about $x_Q$ and subtract pure factors. As in the nonlinear history test the source remainder is $O(R^{1-2a_0-j})$. Expanding the direction in $y$ at $y_P$ gives further error $O(R^{c-2j})$. Therefore, with $(Y,T)=(R^j(y-y_P),R^c(\rho-\rho_P))$, the remaining phase is, up to power errors,

```math
          K_0 X\cdot\rho_P D_{xy}(x_Q,y_P) Y+
                   T X\cdot d_xD(x_Q,y_P).
```

In Cauchy–Schwarz the second term has bounded dual frequency, so take the supremum over a fixed bounded range of that frequency. A fixed summable Fourier expansion in $T$ or reproduction in the bounded Fourier variable allows the same frequency-box estimate as in §3 with $K_0^{d-p+o(1)}K^\lambda$ in place of the previous exponent, by using the spatial marginal only.

For the first term the dual frequency is $-\rho_P P_{e^\perp}a/|x_Q-y_P|$. Replace the centres by actual points with error $o(1/K_0)$ since $a_0>c-j$ and $j>c-j$. Apply (4) at scale $K_0$ but cut off the small $a$ and degenerate directions only at $K^{-\epsilon}$, so the collision upper bound is $K_0^{-1}K^{O_d(\epsilon)+o(1)}$ and discards are power-small in $K$. Use the source-only cut and the insertion of $G$ exactly as in §3. The spectrum intersection costs at most $K_0^{(d-1-p)/2}K^{O_d(\epsilon+\lambda+\gamma_0+\lambda')+o(1)}$, a power saving. This proves (7) in the indicated range, with endpoints by continuity.

## 5. Weighted relative thickness

There is a useful localized version of (1). For any bounded measure with the same $s$-ball bound and any $0<D\lesssim1$,

```math
 \int_{\{|x-x'|\le D\}}1_{\{|w\cdot(x-x')|\le h\}}\,
                d\mu(x)d\xi_x(w)d\mu(x')
          \lesssim C L h D^{s-1}                                     \tag{8}
```

whenever $K^{-1}\le h\le1$. For $D\lesssim h$ use the ball bound. Otherwise partition into cubes of side $D$ and, for each, take its fixed enlargement containing every contributing neighbour; let its total mass be $M$. Apply (1) on this enlargement, rescaling space by $D^{-1}$, with the normalized position measure for both draws. Its ball constant is $O(C D^s/M)$ for radii down to $h/D$. Restoring the two masses costs $M^2$. The result follows by bounded overlap of the enlarged cubes. In particular if $0<\eta<1$ and the cap and ball hypotheses are valid down to the relevant resolution, then

```math
 \int \frac{1_{\{|w\cdot(x-x')|\lesssim\eta |x-x'|\}}}{|x-x'|}
       \,d\mu(x)d\xi_x(w)d\mu(x') \lesssim C L\eta
```

when $s>1$, by summing dyadic shells. In a finite-scale usage with weight $1/\Delta$ and thickness $\eta\Delta$ where $\Delta\ge|x-x'|$, a more direct argument groups by $\Delta$ instead, bounding each integral by (8) with $D$ comparable to $\Delta$ and $h\asymp\eta\Delta$. This sum has the same bound, valid on all those shells with $h\ge K^{-1}$. For smaller $\Delta$ one may use the original ball bound without any angular restriction and the crude kernel bound appropriate to that scale.
