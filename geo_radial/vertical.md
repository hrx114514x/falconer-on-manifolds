# Incidence at the highest bands using the whole second-source scale

This is the remaining incidence argument for [macro.md](macro.md). It combines the low and intermediate bands of [angular-fio.md](angular-fio.md) with [the complementary tree estimate](butterfly.md). Here we write $r=m_{\rm v}$ for the uncontrolled dimension and $S=d/2$, $z_0=S-r$. Thus $r\le d-\lfloor d/2\rfloor-2$, $z_0\ge 3/2$. The new part is needed when $r\ge 1$. The case $r=0$ in macro.md needs only the straight incidence estimate. The radial frequency label $\rho$ is irrelevant to the incidence integral after passing to (13) in [joint-history.md](joint-history.md).

## 1. Scope of the intermediate estimate

Fix $a,g$, $\lambda=R^{-a}$, $K=R^g$ as in (15) of macro.md. Throughout one may decrease the source Frostman exponent to some $s>S$ so that

```math
 m(v)\ge s(a+g)-r(a+g-v)\quad(a\le v\le a+g),\qquad
 m(v)\ge sv,\quad m(v)\le dv\quad(0\le v\le1).                         \tag{3}
```

In particular the first inequality is needed even if $v$ is strictly between $a$ and $a+g$. Write $D$ for a dyadic annulus of $|x'-x|$, with $D/2\le |x'-x|\le D$, and $M=R^v$ for a band of the interval majorant of thickness $H$ ($K^{-1}\le H\le D$), with $M\le K$. Use an upper factor of two on $K$ by fixed rounding if needed. The target is an averaged bound for the absolute value **after band integration**, whose sum with weights $D^{-r}$ is at most $K^{O(\epsilon)+o(1)}$ for arbitrarily small fixed $\epsilon$ up to fixed-order parameter choices. The actual interval estimate follows after multiplying by $H$. In the application to (14), $H$ is comparable to $\delta+lD$ times allowed fixed losses and the factor $(1+KlD)^{-1}$ cancels it up to $K^{-1}$ and those losses. The annuli with $H>D$ use the ball estimate directly.

All low bands with $M\lambda D^2\lesssim1$ are handled by the linear slab test as in angular-fio.md. If $M\lambda D^2\gg1$ but $v\le(z_0+1)a$, (9) of that note suffices without the extra numerical assumption (1) there. In fact $\max(a,v-a)\le z_0 a$ and (3) gives $m(v)-Sv\ge(s-S)v+z_0 a$ for $a\le v\le g$. Choose $S<u\le s$ for the angular bound. The fixed margin $(s-S)a$ pays all small losses, leaving a band bound of order $D^{S-1}$, summable with weights $D^{-r}$ since $S-1>r$. Therefore we need only

```math
                      v>(z_0+1)a,\qquad 2w\le v-a,\quad D=R^{-w}.      \tag{4}
```

The exponent $v$ can vary between bands. All profile counts below are uniform over such choices because the subwindows are selected once for the full interval $[a,a+g]$, then cut at the actual endpoints. There are $O(\log^2 R)$ annulus and band pairs.

## 2. One further first-label test

Use the same notation as angular-fio.md with source anchor $x$, conditioning displacement $z=(x-x_2)/\lambda$, actual pin $y$, and

```math
 e=\frac{x-y}{|x-y|},\quad u_*=\lambda^{-1}\left(e-\frac{x-\lambda z-y}{|x-\lambda z-y|}\right),
 \quad w_*=\frac{u_*}{|u_*|},\quad c_*=\lambda |u_*|/2.
```

The scalar incidence function is

```math
  X(z,x')=w_*\cdot(x'-x)-c_*(|x'-y|-|x-y|).
```

The first label already obeys $|P_{e^\perp}z|,|z\cdot e|\ge\eta$ up to harmless fixed factors, where $\eta=K^{-\epsilon}$. Impose also

```math
                     |(\Pi_x e)\wedge(\Pi_x z)|\ge\eta .              \tag{5}
```

This costs only a power-small further mass **before** the stationary integral in joint-history.md, at the same step as the other tests in §4 of macro.md. Indeed $|\Pi_x z|\ge K^{-\epsilon/8}$ there. For fixed $x,z$ take a unit direction $v_0$ in $P_0$ orthogonal to $\Pi_x z$; such a vector exists since $k\ge2$. If (5) fails, $|v_0\cdot(x-y)|\lesssim K^{-7\epsilon/8}$. Inside the $R^{-\tau}$-neighbourhood of $P$ this confines the pin to the neighbourhood of an affine $(k-1)$-plane of fixed power thickness. Invoke the minimality assertion of macro.md. Existence of a choice for each $x,z$ suffices, as the tested inequality (5) is Borel and the fibre estimate is uniform. The conditional acceptance loss exponent in §5 of macro.md is taken after this test. Thus it is legitimate to impose (5) under the integrated first-label law. The test involves no comparison point $x'$.

Before squaring the volume integral partition the source anchor into diameter $\eta^{B_0}$ and projection patches to accuracy $\eta^{B_0}$, with fixed large $B_0$, as permitted in §6 of joint-history.md. There are polynomially many in $1/\eta$. Keep for each patch a fixed projection $\Pi$ within $\eta^{B_0}$ of the $\Pi_x$ on that patch, and put $N=\ker\Pi$ of dimension $r$. In estimating the positive incidence upper bound **after** integration in the second displacement, no cut involving that displacement is needed. We may keep $x'$ restricted to the same macro patch as $x$ and the cone $|\Pi(x'-x)|\ge |x'-x|/2$, enlarging this to $1/3$ if using a smooth cutoff. One can drop all remaining second-label cutoffs by positivity before using Fourier inversion. In particular no condition involving $z$ and $x'$ jointly other than the incidence itself need be retained. This is essential to the separated weights in the two oscillatory estimates.

## 3. Normal coordinates and the paired tree scales

Fix $x,y$ and the annulus $D$ satisfying (4). Integrate first in $z,x'$ in the band, using only $z$ and $x'$ multipliers separately. The $z$ law is bounded by the law of the conditional second draw $x_2$ in the $\lambda$-parent of $x$ in the selected source class. The $x'$ measure is bounded by the full selected class. The volume calculation with random slicing costs the annular weight $D^{-r}$ outside this integral; no normalization of the $x'$ distribution on the annulus is made.

The mixed derivative in $(z,x')$ of $X$ is, up to transposition,

```math
  \frac{I-ee^T-nn^T}{|P_{e^\perp}z|}+O(\lambda\eta^{-C}),
       \qquad n=\frac{P_{e^\perp}z}{|P_{e^\perp}z|}.
```

This follows by differentiating $w_*$ and $c_*$, using smooth dependence on $\lambda$ away from vanishing transverse displacement. The displayed projection is onto $\operatorname{span}(e,z)^\perp$. Restricted bilinearly to $N\times N$ its smallest singular value is bounded below by a fixed power of $\eta$: by (5) the projection from $\operatorname{span}(e,z)$ to the exposed space is injective with this lower bound, hence every unit vector of $N$ is at least this distance from $\operatorname{span}(e,z)$. This remains true for the actual mixed matrix on two spaces within $O(\eta^{B_0})$ of $N$.

Use an orthonormal frame in $N$ for the last coordinates, and the two maps

```math
  z\mapsto\left(\frac{\Psi(x)-\Psi(x-\lambda z)}{\lambda},\ P_N z\right),
 \qquad
  x'\mapsto\left(\frac{\Psi(x')-\Psi(x)}{D},\ \frac{P_N(x'-x)}{D}\right).
 \tag{6}
```

In the second case view the input first in units of $D$. These are local changes of variables uniformly bi-Lipschitz on the needed fixed enlargements, with all fixed derivatives controlled by subpower factors. In the moving case the distance to the affine plane is at least $R^{-o(1)}$ and the spatial patch diameter is at most a small fixed power of $R^{-1}$. On an enlargement the derivative is arbitrarily close to the central derivative; invertibility follows by comparison on segments. In particular the vertical inverse derivatives have images in $\ker\Pi_{x-\lambda z}$ and $\ker\Pi_{x'}$, within $O(\eta^{B_0})$ of $N$ after fixed changes to $B_0$. Thus in (6) the normalized phase $\Phi=X/D$ has the required invertible vertical mixed derivative, with losses polynomial in $\eta^{-1}$ and subpower factors. Its mixed derivatives after normalization are bounded with the same type of losses. Subdivide the unit patches in these coordinates a fixed power of $\eta$ further when necessary to have uniform mixed inverse bounds on convex enlargements and to keep (5) and the lower transverse bound. Such subdivisions in $z$ may depend on $x,y$, as these are fixed in this estimate. They are harmless by the triangle inequality. Each frequency parameter in the annular Fourier representation of $\psi$ is bounded away from zero, so the estimate is uniform after multiplication of the phase by that parameter.


Use $Q=MD=R^{v-w}$ in the full-width form (2) of [butterfly.md](butterfly.md). The two supports in (6) have the following horizontal grids. A normalized depth $h$ in the first factor corresponds to spatial depth $a+h$ at $x_2$. Thus all its depths through $p=v-w$ are available by (3) and the subwindow hypothesis. In the second factor this depth corresponds to spatial depth $w+h$ at $x'$, so the initial interval of normalized length $b=(a-w)_+$ is uncontrolled, after which all depths through $v$ are covered. In the original spatial subwindows, use the actual $\Psi$ coordinates, not a horizontal projection independently re-frozen at the very finest depth. A parent in either new chart maps into boundedly many original parents by inverse Lipschitz continuity. Each of the original horizontal child cells meets only boundedly many new horizontal cells of comparable scale, since their coordinates are exactly the $\Psi$ coordinates after fixed translation, sign and dilation. Thus the projected-count hypothesis transfers to both trees. The respective good interval lists, after reversal of the second and intersection in the complementary tree estimate, are finite with all losses bounded as there. They work uniformly for varying $v,w$ by clipping the original fixed subwindows, subdividing good intervals or rounding at finitely many additional endpoints. The number of blocks is bounded in terms of the original list size. An uncontrolled initial piece of size $\Delta$ in the source profile is allowed here at additional cost $R^{O_d(\Delta)}$, since it may simply be included among the exceptional subwindows of each factor.

The mass of the conditional first factor is at most one. The largest mass of a normalized depth-$p$ cube there is at most

```math
      R^{m(a)-m(a+v-w)+o(1)} K^{\epsilon'}
```

by the nonlight-parent condition and the upper bound at its final scale. The second factor has total mass at most $R^{-m(w)+o(1)}$ on the annulus, since this lies in a bounded number of depth-$w$ cubes. Its largest normalized final cube has mass at most $R^{-m(v)+o(1)}$. These estimates also hold for arbitrary restricted factors as used above. Apply (2) of butterfly.md with $k=d-r$, taking $b=0$ if $w\ge a$. The absolute value of the resulting oscillatory integral for the band, including its factor $M$, is bounded by

```math
   R^{v-\mathcal G+O_d(\epsilon_*)+o(1)}\eta^{-C}K^{O(\epsilon')},
 \qquad
 2\mathcal G=m(w)+m(a+v-w)-m(a)+m(v)
               -r(v-w)-(d-r)(a-w)_+.                                \tag{7}
```

Here $\epsilon_*$ bounds the uncovered lengths including any small initial gap. The factor $\eta^{-C}$ is harmless for a fixed finite list, chosen before the loss parameter $\epsilon$ in $\eta=K^{-\epsilon}$. The subwindow count uses the pre-chosen limiting profiles, so this order is possible. For a restricted initial extension of a gap, take its length sufficiently small before fixing the final list and losses.

## 4. Numerical margin and conclusion

Use $m(a)\le d a$, $m(w)\ge S w$ and (3) at $v,a+v-w$. The latter two depths lie in $[a,a+g]$ by (4) and $v\le g$. We obtain

```math
 2\mathcal G\ge -r a+r v+2z_0 g+S w -(d-r)(a-w)_+ .
```

For $w\le a$ this yields

```math
 2(\mathcal G-v-rw)\ge
            (r+2z_0-2)v-2S a+3z_0 w.
```

By (4) the right-hand side has a fixed positive margin for $r\ge2$, $z_0\ge 3/2$: at $v=(z_0+1)a$ the coefficient of $a$ equals

```math
            (z_0-1)r+2(z_0^2-z_0-1).
```

It is increasing in $z_0$ there and at $3/2$ equals $(r-1)/2$. For $r=1$ the high-band range is empty in the relevant dimensions (or use the strict gap $s>S$ in (3)).

For $w>a$ the lower bound is

```math
 2(\mathcal G-v-rw)\ge -r a+(r+2z_0-2)v+(z_0-r)w .
```

When $z_0\ge r$ this is already positive with a fixed margin by (4). Otherwise insert $w\le(v-a)/2$ to obtain the lower bound

```math
                    \tfrac12(r+5z_0-4)v-\tfrac12(r+z_0)a ,
```

again positive with a fixed margin. All these margins are independent of the number of blocks. They are retained after the allowed losses in (7), taking them small enough in the specified order. Thus (7) pays the full annular weight $D^{-r}$ and retains a power gain. Summing over the bands and annuli proves the required weighted incidence estimate.

Consequently for the full-width history step the extra restriction $m_{\rm v}\le(S-m_{\rm v})^2$ of angular-fio.md is unnecessary. The three inputs are the original linear slab estimate for $M\lambda D^2\lesssim 1$, the angular–radial estimate up to $v=(S-m_{\rm v}+1)a$, and the two-variable normal oscillatory estimate thereafter. This calculation concerns the maximal Fourier problem, not the positive-length pinned question.
