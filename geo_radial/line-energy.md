# A conditional line-space estimate at finite resolution

This lemma works at arbitrary ratios of aperture and parent radius. We use the parameter $w$ for the geodesic from $x$ to $y$ and the coordinates $B_w$ of [geodesic.md](../geo_eikonal/geodesic.md), with the two stationary directions interpreted as in [oriented.md](../riem/oriented.md). Put $n=d-1$. Work on small separated patches of the common local chart and in a compact direction chart, splitting into finitely many when necessary. All spheres are given smooth local coordinates.

Let $\eta$ be a probability of labels whose spatial coordinates $y$ lie in a ball of radius $l\lesssim1$ about $y_0$. After rescaling by $l^{-1}$ assume their distribution has ball exponent $p$ with loss $C_p$ down to scale $0<\delta<1$. Let $\mu$ be a probability of points $x$ on the opposite patch. Let $G$ be a Borel pair relation (labels are allowed). Assume for each label $y$ the distribution of $w(x,y)$ in $x$ restricted to the corresponding section of $G$ has cap bound $C_u r^u$ for $\delta\le r\le1$. No bound on the angular distribution at an $x$ is assumed. If $p+u>2n$, then

```math
 \iint_G \eta\{y':|w(x,y')-w(x,y)|\le C_0 l\delta\}\, d\mu(x)d\eta(y)
       \lesssim C_p C_u\, \delta^n.                                   \tag{1}
```

The comparison label $y'$ need not be in the relation. Constants independent of $l,\delta$ depend on the local chart data, $C_0$ and the exponents. For $p+u<2n$ replace $\delta^n$ by $\delta^{p+u-n}$; at equality one may multiply by $\log^2(2/\delta)$.

Define $Z_w(y)=(B_w(y)-B_w(y_0))/l$. The maps in rescaled source variables have uniformly bounded derivatives with all fixed numbers of angular derivatives, including the Lipschitz bound in $w$. Let $\lambda$ be the line-space measure given by integrating $dw$ times $(Z_w)_\#\eta$ in a slightly enlarged direction chart (use a fixed smooth cutoff). Let $\sigma$ be the image of the pair restriction under $(x,y)\mapsto(w(x,y),Z_{w(x,y)}(y))$. For $r\ge\delta$, $z=(w,b)$ in this chart, put

```math
  U_r(z)= r^{-n}\eta\{y': |Z_w(y')-b|\le C_1r\},\qquad C_1\gg1
```

with a fixed large $C_1$. Two elementary comparisons drive the estimate:

```math
 \sigma(B(z,r))\lesssim C_u r^{u+n}U_r(z),\qquad
 U_r(z)\lesssim (K_r*\lambda)(z).
 \tag{2}
```

Indeed the first follows by first restricting $y'$ using the Lipschitz bound of $Z$ in $w$, then using the cap hypothesis at that $y'$. For the second comparison take a nonnegative Schwartz kernel on $\mathbb R^{2n}$ bounded below on a large fixed ball and with compact Fourier support, scaled to radius $r$; integrate over a $w$-neighbourhood of radius comparable to $r$ in the enlarged chart. The second comparison is needed only on the support of $\sigma$. Radii larger than a small fixed constant cost bounded terms. One can enlarge the fixed support ball of the unscaled kernel to accommodate $C_1$.

For a smooth bandpass $\Delta_M$ at Fourier scale $1\le M\lesssim 1/\delta$ in line space,

```math
                \|\Delta_M\lambda\|_2^2\lesssim C_p M^{n-p}.             \tag{3}
```

Here and below a fixed upper factor in the range $M\lesssim1/\delta$ is harmless. To verify (3), use dual variables $(\xi,\zeta)$ to $(w,b)$. When $|\xi|\gg|\zeta|$, repeated integration by parts in $w$ gives arbitrary power decay by the bounded derivatives of $Z_w$. Otherwise $|\zeta|\asymp M$. Plancherel in $w$ reduces the bound to

```math
 \int\!\!\int_{|\zeta|\asymp M}
   \left|\int e^{i\zeta\cdot Z_w(y)}\,d\eta(y)\right|^2 d\zeta\,\psi(w)\,dw
```

for a fixed smooth compactly supported $\psi\ge0$. Smoothly enlarge the $\zeta$ annulus. For $y\ne y'$, the gradient in $(\zeta/M,w)$ of the phase difference has size $\gtrsim M|y-y'|/l$. Indeed if $B_w(y)-B_w(y')$ is small compared with $|y-y'|$, the angular Hessian of $\phi(y,w)-\phi(y',w)$ is uniformly invertible after division by $|y-y'|$, by the nondegenerate extrema on the normalized phase and compactness. In the other case the $\zeta/M$ gradient suffices. Higher derivatives cost $O_j(M|y-y'|/l)$. The kernel is $O_L(M^n(1+M|y-y'|/l)^{-L})$. Integration against the rescaled ball bound proves (3).

Set $A=1+\sup_{\delta\le r\le 1}\int U_r\,d\sigma$. For a smooth low-pass convolution $P_M$ with scale $1/M$ on line space, (2) gives

```math
                 \|P_M\sigma\|_2^2\lesssim C_u M^{n-u} A .             \tag{4}
```

To see this, integrate the absolute kernel bound $O_L(M^{2n}(1+M|z-z'|)^{-L})$ and sum over annuli from $1/M$ upwards using (2); use scale $\delta$ if $1/M$ is smaller by a bounded factor. Bound the supremum in $A$ by pairing $K_r*\lambda$ with $\sigma$. Smoothly partition into dyadic bands $M\lesssim1/r$. At each band insert a low-pass on $\sigma$ equal to one on that band. Cauchy–Schwarz, (3), (4) yield

```math
         A\lesssim 1+(C_p C_u A)^{1/2}
                \sum_{1\le M\lesssim1/\delta\ {\rm dyadic}}
                    M^{(2n-p-u)/2}.
```

This proves the stated bounds on $A$ by division by $\sqrt A$ (take $C_p,C_u\ge1$). Finally, $B_{w(x,y)}(x)=B_{w(x,y)}(y)$. If $|w(x,y')-w(x,y)|\le C_0 l\delta$, the uniform angular derivative bounds for $B$ give $|Z_{w(x,y)}(y')-Z_{w(x,y)}(y)|\lesssim C_0\delta$. Thus the left side of (1) is at most $\delta^n A$ upon the initial choice of $C_1$. This proves the lemma.
