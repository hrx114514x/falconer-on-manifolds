# Joint-frequency history with later normal growth

A local Euclidean $TT^*$ calculation. Its purpose is to keep the scalar frequency variable as well as all spatial pin variables while testing a whole interval of depths. It uses the **actual first source point** as the anchor. All distances here are Euclidean. At the end we state exactly the incidence estimate used for the other part of the argument.

Use distinct names for the two lengths $l$ (pin radius) and $\lambda$ (source radius). Both are small negative powers of $R$. Put $K=R l\lambda$, $\delta=1/K$, with $K$ a positive power of $R$. No inequality between $\lambda$ and $\delta$ is assumed. The two points of a microscopic source pair are $x,x-\lambda a$ with $|a|\lesssim 1$, and the pins are $(y,\rho)$ in a box of side $l$ about $(y_0,\rho_0)$, $\rho\asymp1$. The pin and source patches are bounded and separated. Write

```math
 r=|x-y|,\quad e=(x-y)/r,\quad
 v=T(x,a,y)=\frac{r-|x-\lambda a-y|}{\lambda},\qquad
 u=-\nabla_y T=\frac{e-e_-}{\lambda},\quad
 e_-=\frac{x-\lambda a-y}{|x-\lambda a-y|}.
```

We use primes to indicate the second label $(x',a')$ at the same pin and the same scales. The basic identities are

```math
 e\cdot u=\lambda|u|^2/2,\qquad a=v e+(r-\lambda v)u .                \tag{1}
```

All functions here have bounded derivatives of every fixed order in $x,y,a$ down to $\lambda=0$ by the integral form of the first difference.

Choose a loss parameter $\eta=K^{-\epsilon}$ with arbitrarily small fixed $\epsilon>0$, and impose $|u|,|u'|,|v|,|v'|\ge\eta$ at the pin centre. We use a fixed orthogonal projection $\Pi$ whose complementary dimension is $m$ and suppose $m\le(d-2)/2$. One can equally use projections within $1/20$ of $\Pi$ depending on the source position. At first we work with $D=|x-x'|>0$, $n=(x-x')/D$, under

```math
                    |\Pi n|\ge 1/2,\qquad D\le\eta^{B_0}.            \tag{2}
```

Here $B_0$ is a sufficiently large fixed constant. Below, a loss $\eta^{-O(1)}$ always means a fixed power with exponent independent of the small $\epsilon$. We may take $l,\lambda,\delta$ smaller than any of the fixed powers of $\eta$ required in the argument by choosing $\epsilon$ last. The stringent choices for $B_0$ concern only pointwise algebra, not any power that depends on $B_0$ itself.

Let $I(x,a,x',a')$ be the integral against a smooth cutoff of bounded support with bounded derivatives in $Y=(y-y_0)/l$, $S=(\rho-\rho_0)/l$ of

```math
                      \exp(i(K/l)\rho(T-T')) .                        \tag{3}
```

The following estimates are uniform in such cutoffs. Errors $O(K^{-M})$ for any prescribed $M$ are allowed. No source derivatives are required of weights multiplying $I$.

## 1. Gradient and the large-curvature case

At the centre write $q=|u-u'|+|v-v'|$. Derivatives of order at least two of the rescaled phase divided by $K$ are bounded by $O_j(l(D+|a-a'|))$. By (1), $|a-a'|\lesssim D+q$. Hence we may discard

```math
                   q>\eta^{-1}(\delta+lD)                             \tag{4}
```

by integration by parts. Indeed in this case the gradient is $\gtrsim Kq$ throughout the support, all higher derivatives are $O_j(Kq)$, and $Kq\ge\eta^{-1}$. An integration count depending on $M,\epsilon$ suffices. Outside (4), conditionally on $x,a,x'$ and this centre, $a'$ lies in a ball of radius $O(\eta^{-1}(\delta+lD))$ by (1).

If $K l D\le\eta^{-B_1}$ for a sufficiently large fixed $B_1$, this already restricts $a'$ to a single enlarged $\delta$-ball with power losses in $\eta$; use the trivial integral bound. Otherwise $q\lesssim\eta^{-1} lD$. Set

```math
                        p=(r-r')/D,\qquad |p|\le1 .
```

If $|p|\ge\eta^{B_2}$ at the centre, the bound is

```math
             |I|\lesssim \eta^{-O(1)}(K l D)^{-d/2}.                  \tag{5}
```

Here $B_2$ is fixed large and $B_0$ and the smallness of $l,\lambda$ may be chosen after $B_2$.

To prove (5), up to a simultaneous sign the $y$ Hessian of the unperturbed $T$ is

```math
 u\otimes w+w\otimes u+\frac{v}{r^2}(I-ee^T),\qquad w=e/r .
```

For the difference of the two Hessians this formula using the actual $u,v$ has error $O(\lambda(D+|a-a'|))=O(\lambda D)$ by smooth dependence. In the second Hessian one may use $u,v$ in place of $u',v'$ at cost $O(q)$. Put $d_0=|w-w'|\asymp D$, $z=(w-w')/d_0$, $b_0=(w+w')/2$. The Hessian difference divided by $d_0$ then has the form

```math
 z\otimes(u-v b_0)+(u-v b_0)\otimes z +2v(b_0\cdot z)I
                          +O(\lambda+\eta^{-1}l).
```

Now $|b_0\cdot z|\asymp |p|$ and $|u\cdot z|\lesssim\lambda+\eta^{-1}l$: for the second assertion subtract $u\cdot w=\lambda |u|^2/(2r)$ and the analogous primed identity and use the gradient comparison. Also $|u\cdot b_0|\lesssim\lambda+q$. Thus the perpendicular projection of $u-vb_0$ to $z^\perp$ has length $\gtrsim\eta$. In the plane it spans with $z$ the main two-dimensional block has first diagonal entry $2u\cdot z$, off-diagonal magnitude $\gtrsim\eta$, and bounded second diagonal. On the orthogonal complement the eigenvalue is $2v(b_0\cdot z)$. This proves invertibility with inverse norm a fixed power of $1/\eta$, uniformly on the rescaled pin patch. Integrate in $Y$ for fixed $S$. The Hessian after division by $KlD$ stays within $O(l)$ of its centre, with higher derivative bounds $O_j(1)$, giving (5) by the oscillatory estimate of §4 below.

## 2. Exact normal form at the reflected set

In the remainder assume $|p|\le\eta^{B_2}$ at the centre. All these quantities are smooth in $y$ with uniform fixed-order derivative bounds, including $p$ by the difference quotient (with $D$ fixed). Let

```math
 A=n\cdot a,\qquad b=a'-(I-2nn^T)a=B n+C,\qquad C\perp n,\qquad
 \alpha=\frac{2A-B}{D}=\frac{n\cdot(a-a')}{D}.
```

The symbol $C$ in this calculation denotes a vector. The preceding estimates give $|\alpha|\lesssim1$. Define

```math
 Z=P_{n^\perp}(x-y),\qquad t=(r+r')/2,\qquad Q=\alpha t-v.
```

An exact identity is

```math
 \begin{split}
 F&=[r'-\lambda(v+v')/2]\,(v-v')\\
  &=D p Q+\frac D2(1-\lambda\alpha)B
            -(Z-\lambda a_\perp)\cdot C+\tfrac{\lambda}2|C|^2 ,
       \qquad a_\perp=P_{n^\perp}a.                                 \tag{6}
 \end{split}
```

Indeed $rv-\lambda v^2/2=(x-y)\cdot a-\lambda |a|^2/2$ and $n\cdot(x-y)=D/2+tp$. Subtract the primed identity and use $|a'|^2-|a|^2=-D\alpha B+2a_\perp\cdot C+|C|^2$. In particular, even when $D$ is arbitrarily small there is no term of size $\lambda B$ in place of $\lambda DB$.

At the centre the following bounds follow directly from (1) and (4):

```math
 \begin{split}
 a-a' &= v(e-e') + Dp u + O(q),\\
 e-e' &= D(n-p e)/r',\qquad n\cdot u=\lambda p |u|^2/2 + O(q/D),\\
 |\alpha-v/t| &\lesssim |p|+q/D,\qquad |C|\lesssim D|p|+q,\\
 |Q|&\lesssim |p|+q/D.
 \end{split}                                                         \tag{7}
```

For the formula on $n\cdot u$, take the scalar product with $u$ in $Dn=r e-r'e'$ and insert (1). These bounds apply up to harmless fixed changes uniformly over the patch.

Use coordinates $(p,Q,\theta)$ in $y$, with $d-2$ additional linear coordinates $\theta$ chosen in $Z$-space. We record why they are well conditioned and why the second fundamental form needed below is nonzero. The coordinate pair $(p,Z)$ is regular: $\partial_n p$ is bounded away from zero by the formula for $e-e'$, since $p$ is small. For fixed $p$, the level equation for $Q$ can be examined at $p=0,\lambda=0$. Then

```math
 Q=\frac{\alpha(|Z|^2+D^2/4)-AD/2-a_\perp\cdot Z}{r}.
```

At the centre $|\alpha|\gtrsim\eta$. The gradient in $Z$ at fixed $p$ is bounded below by a fixed power of $\eta$. In fact at $p=0,\lambda=0$ it equals $\alpha Z/r+P_{n^\perp}u$, and (7) gives $|\alpha|\gtrsim\eta$, $Z\cdot u=O(|p|+q/D+\lambda)$ there up to the centre perturbation. Equivalently the $Z$-gradient has a component of size $\gtrsim\eta$ in the $Z$ direction, since $|Z|\asymp1$. The same calculation holds on the small patch by smooth perturbation. In particular

```math
 |(Z-\lambda a_\perp)\cdot\nabla_Z Q|\gtrsim\eta,
 \tag{8}
```

where $\nabla_Z$ keeps $p$ fixed. At $p=0,\lambda=0$ any level $Q=q_0$ satisfies the displayed numerator equal to $q_0r$. The Hessian of the resulting equation in $Z$ is $2\alpha I-q_0\nabla_Z^2r$. Thus at the levels $|q_0|\lesssim\eta^{B_2}+\eta^{-1}l$ the second fundamental form of the level inside $n^\perp$ has all $d-2$ principal curvatures bounded away from zero by a fixed power of $\eta$. This persists at small $p,\lambda$ by the same derivative bounds. All changes of variables and any fixed number of derivatives cost fixed powers of $1/\eta$. Choose $\theta$ as the projection to the tangent space to the level at the centre. In these coordinates $Z=Z(p,Q,\theta)$. Its first $\theta$ derivatives span the tangent space at every nearby point.

Also replace $\rho$ by $\sigma=\rho/[r'-\lambda(v+v')/2]$. This is a smooth change with inverse of uniformly bounded norm and transforms the phase to $(K/l)\sigma F$. The scaled support in all new coordinates about their centre values has radius $O(l\eta^{-O(1)})$ before division by $l$. The change of the cutoff and Jacobian only costs fixed derivative powers of $1/\eta$ in the scaled variables.


## 3. The thin graph for the second displacement and the remaining oscillation

Two kinds of derivatives of the phase now see **only** the small vector $C$ as their variation. In (6) take the $\theta$-derivatives and apply $\partial_\sigma-(Q/\sigma)\partial_Q$ to $\sigma F$. At the centre we obtain, necessarily up to negligible errors in the oscillatory integral,

```math
 \begin{split}
 |Z_{\theta_i}\cdot C|&\le \eta^{-O(1)}(\delta+l|C|),\\
 \left|\frac D2(1-\lambda\alpha)B
       -(Z-\lambda a_\perp-Q Z_Q)\cdot C+\tfrac{\lambda}2|C|^2\right|
     &\le\eta^{-O(1)}(\delta+l|C|).                                 \tag{9}
 \end{split}
```

Indeed if a bound fails with a sufficiently large fixed loss, the same component stays large throughout the box, while the variation and higher derivatives in these fields, in the scaled coordinates, are $O_j(\eta^{-O_j(1)} l |C|)$ for the normalized first derivative. For the second field one can use $(\sigma,\sigma Q)$ instead of $(\sigma,Q)$ so it is a coordinate derivative. More explicitly, along either chosen coordinate the derivatives of $Z$ of order $j$ are $O_j(\eta^{-C j-C})$ for a fixed $C$ by implicit differentiation of the displayed equations; the loss in differentiating the cutoff is similar. The scaled derivative of the oscillatory phase has size at least $K\eta^{-C'}(\delta+l|C|)$ and successive derivatives from order two on are bounded by $K l^{j-1}|C|\eta^{-Cj-C}$ at order $j\ge2$. Integrate by parts as many times as desired after choosing $C'$ larger than a fixed multiple of $C$. Thus these tests cost only a fixed power of $1/\eta$ independent of the desired remainder order.

The linear map on $n^\perp$ formed by the $d-2$ tangent rows and the last vector row in (9) has inverse bounded by $\eta^{-O(1)}$ by (8), for $Q$ small. We have $|C|\lesssim D|p|+q$ from (7), thus small. Absorbing $\lambda |C|^2$ and the thickness term yields

```math
 \eta^{O(1)}D|B|-O(\eta^{-O(1)}\delta)\ \le\ |C|\
                \lesssim \eta^{-O(1)}(D|B|+\delta).                    \tag{10}
```

For fixed $x,a,x',y_0$, regard $B$ as the free variable. All the rows in (9) may be taken at the centre, using a common choice of $\theta$ at that centre for $B$ in a small interval. Their $B$ dependence is smooth through $\alpha=(2A-B)/D$, with derivatives of first order bounded by $\eta^{-O(1)}/D$. On each such interval solve the corresponding **equalities** in (9) for the small solution $C=C_*(B)$. Existence and uniqueness follow by contraction from the invertible linear part and the tiny Lipschitz norm of $\lambda |C|^2/2$ there. By (9)–(10),

```math
 |C-C_*(B)|\lesssim \eta^{-O(1)}(\delta+lD|B|),\qquad
 |C_*'(B)|\lesssim\eta^{-O(1)}(D+|B|).                               \tag{11}
```

For the derivative, the term from moving the matrix is bounded by $\eta^{-O(1)}|C_*|/D$ and $|C_*|\lesssim\eta^{-O(1)}D|B|$. The scalar derivative of $D(1-\lambda\alpha)B/2$ is $O(D+\lambda |B|)$. The number of intervals needed is $\eta^{-O(1)}$: split the bounded $\alpha$ range into such intervals, choosing the same coordinates at a witnessing value on each and extending invertibility by continuity. Only values with $|B|\lesssim |p|+q/D$ are relevant by (7) and $|A|\lesssim |p|+D+q/D$; more precisely $B=2A-D\alpha$ and the leading $D$ cancels at $p=0=q/D$, as is also immediate by subtracting the reflected vector in the first identity of (7). One may in any case use $|B|\lesssim |p|+D+q/D$, which suffices. Taking $B_2,B_0$ large makes the bound on $C_*'$ smaller than $1/10$ there, uniformly on the relevant intervals including between two witnessing values in one interval. In particular

```math
                    B\longmapsto (I-2nn^T)a+B n+C_*(B)
```

is a uniformly Lipschitz curve whose projection to $\Pi$ is uniformly inverse Lipschitz by (2). This last assertion persists with projections within $1/20$ of $\Pi$.

We claim the bound

```math
 |I|\lesssim \eta^{-O(1)}(1+K l D)^{-1}
                        (1+K l D|B|)^{-(d-2)/2}.                     \tag{12}
```

Keep the two variables $p,Q$ and apply oscillatory integration in those variables alone if $K l |C|\le 1$. The Hessian of $F$ on that block divided by $D$ is within $O(\eta^{-O(1)}|C|/D)$ of the off-diagonal identity. This is sufficiently small by (7) and our hierarchy. This proves (12) in this case using (10). Otherwise $|C|\gg\delta$, and the first equations of (9) imply $C/|C|$ is close to one of the two normals to the level of $Q$ in $Z$-space at the centre. The block $-C\cdot Z_{\theta\theta}/|C|$ is therefore uniformly invertible up to fixed powers of $1/\eta$ by the curvature estimate in §2. The mixed block has norm $O(\eta^{-O(1)}|C|)$. Rescale the $p,Q$ displacements by $\sqrt{K D/l}$ and the $\theta$ displacements by $\sqrt{K |C|/l}$. For fixed $\sigma$ the normalized Hessian of the phase in these variables has invertible diagonal blocks with polynomial control in $1/\eta$, and mixed block bounded by $\eta^{-O(1)}\sqrt{|C|/D}$, sufficiently small. This Hessian stays close to its value at the centre because of the small original diameter and the exact bilinear term $DpQ$; all varying terms in its spatial derivatives carry the factor $|C|$. All derivatives from order two on in the new scales have polynomial control, since both $KlD$ and $Kl|C|$ are $\ge1$. The normalized integral costs a power of $1/\eta$ by §4. Restoring volume factors gives (12). This argument does not switch from stationary phase to a gradient estimate at a fictitious critical point.

## 4. Oscillatory estimate and ordering of parameters

In (5) or (12), after the indicated rescaling in the oscillatory variables, the Hessian is within less than half the smallest singular value of a fixed invertible matrix of inverse norm $\eta^{-O(1)}$. One can assume this on a convex box containing the integration support, by taking the original patch and $l$ small, and in the new local coordinates extending the box by a fixed power of $1/\eta$ if necessary. Thus the gradient increases distances by at least $\eta^{O(1)}$ by comparison with that matrix on each segment. In $k$ integration variables, the volume of the region where the gradient has size $\le H$ is bounded by $\eta^{-O(1)}H^k$. Use the trivial bound below gradient size one and a smooth partition into dyadic annuli of sizes $H\ge1$ elsewhere. More than $k$ integrations by parts with the gradient divided by its squared length give a summable bound $\eta^{-O(1)}H^{-k-1}$ for the integrand on each annulus, using the uniform higher derivatives and cutoff bounds. This proves the asserted polynomial loss. Nonoscillatory variables are integrated on their original normalized supports. The bounds in §§1–3 use a finite hierarchy: choose the powers for the nondegeneracy assertions at $p=0$ from polynomial inverse bounds in $\eta$, then take $B_2,B_0$ larger than those powers. The minimum singular values in the complementary region $|p|\ge\eta^{B_2}$ are now fixed powers of $\eta$. Choose $B_1$ large if needed, then take $\epsilon>0$ so small that $l,\lambda,\delta$ and their fixed positive powers used in these comparisons are smaller than the required powers of $\eta$.


## 5. The required displacement estimates and a covering argument

Here is a form compatible with delays in horizontal exposure. For each original source anchor $x$ take the conditional law $\tau_x$ of $a=(x-x_2)/\lambda$ with $x_2$ in the same $\lambda$-cell. Suppose, up to factors $K^\epsilon$ or subpower, that its $\delta$-ball masses are $\le W$, and that in the logarithmic interval $[0,1]$ of the rescaled displacement the following holds. For almost every $t_0$ there are arbitrarily small positive $h_0$ such that, with $t_1=t_0+h_0$, in **each** occupied cell of radius $\asymp K^{-t_0}$ there are at most $K^{o(1)}$ possible projected cells of radius $K^{-t_1}$ for projection to $\Pi_x$ of complementary dimension $m$, $\|\Pi_x-\Pi\|\le1/20$. One may use fixed dyadic cells, with bounded changes of neighbourhoods, and may incur subpower losses independently for each fixed finite list of intervals. More generally the projected-cell count may have loss $K^{C\epsilon}$ as long as it can be chosen arbitrarily small after selection of the finite list. For instance it follows from an upper bound on the number of joint fine descendants with the coarse cell fixed, by comparing the masses in the full class profile at the two resolutions.

Select a finite disjoint list of these intervals leaving at most $\epsilon$ of the whole interval uncovered, by Vitali and finite truncation. The following consequences hold uniformly for $\delta\le b_*\lesssim1$:
* A ball of radius $b_*$ has $\tau_x$-mass at most $K^{O_d(\epsilon)+o(1)}W(b_*/\delta)^m$.
* The part within distance $b_*$ of any bounded uniformly Lipschitz curve whose projection to $\Pi_x$ is uniformly inverse Lipschitz obeys the same bound, with no further factor proportional to its length divided by $b_*$.

For the second assertion, follow the fixed list from unit scale down to $b_*$. In each active interval up to that scale, within each surviving parent there are subpower many projected cells at the next level. The portion of the curve corresponding to each projected cell enlarged by $O(b_*)$ is of diameter bounded by a fixed multiple of that level's radius, by the inverse Lipschitz property. Thus only a bounded number of full cells are needed for each projected one. The interval straddling $b_*$ may be split there: the first part uses the same bound by projecting the fine projected cells back up. For its second part the projected cells at the end are still bounded in number in each new smaller parent, since that parent is contained in one old parent (or boundedly many). Below $b_*$ each projected cell permits $O(K^{m(t_1-t_0)})$ full child cells in the parent, by covering its $m$ uncontrolled coordinates. Gaps in the list use the trivial $d$-dimensional cost. This proves the second assertion by multiplying and using the pointwise $\delta$-ball bound; the first follows starting at $b_*$. Fixed constants and subpower factors over the finitely many selected intervals remain subpower. Fibre coordinates depending smoothly on the anchor may be frozen within intervals shorter than the logarithmic separation of the anchor and micro scales: variation of the frame on a spatial parent times the parent diameter in displacement coordinates is smaller than the final resolution on that short interval.

## 6. Integration, conditional on an endpoint incidence bound

For a retained first label $(x,a)$ and an actual pin $y$ write

```math
 \Xi_{x,a,y}(x')=
   \frac{u}{|u|}\cdot(x-x')-\frac{\lambda |u|}{2}
          \left(|x-y|-|x'-y|\right).                                    \tag{13}
```

By (1), if $q$ at the pin centre obeys the reverse of (4), then

```math
 |\Xi_{x,a,y}(x')|\ \lesssim\eta^{-O(1)}(\delta+lD)
```

for any actual pin in the same box. Indeed subtract the identities $u\cdot(x-y)=\lambda r|u|^2/2$ and its primed version; changing $y$ alters the differences of the two gradients and the two $T$'s by $O(l(D+|a-a'|))$. This necessary test involves $x'$ but not $a'$. When $\lambda D\le\delta+lD$ the last term in (13) may be discarded, and (8) in [spectrum.md](spectrum.md) applies under its angular hypotheses: the true normal $u/|u|$ differs from the unperturbed one by $O(\lambda/\eta)$, costing at most the allowed width after multiplication by $D$.

The remaining integration requires the following bound, stated explicitly to distinguish it from the stationary-phase analysis. Let $D_0$ be a dyadic distance scale, $r_0=\delta+lD_0$. The sufficient estimate on original anchor draws, displacements and actual pins is

```math
 \Pr\{D_0/2<|x-x'|\le D_0,\ |\Xi_{x,a,y}(x')|\le\eta^{-O(1)}r_0,
                  \ (x,y)\in G,\ \text{first-label cutoffs}\}
     \lesssim W_0\, r_0\, D_0^{s-1},                                    \tag{14}
```

with $W_0$ a fixed polynomial loss in $1/\eta$ and a subpower loss in $K$. The angular hypotheses determining the first-label cutoffs are allowed to be imposed before this bound. If $r_0\gtrsim D_0$ the ball bound alone suffices. It also suffices for the sum below to have (14) after summing dyadic scales with weights $D_0^{-m}/r_0$ over $D_0\ge\delta$, with the resulting upper bound $K^{O(\epsilon)+o(1)}$. The count for (14) uses the full law of $x'$ on the right, and there is **no** independent extra assumption on $a'$ there.

To arrange (2) before squaring, take the source input to the dual oscillatory integral in $(Y,S)$ and apply Jensen after binning $x$ into fixed patch cells of diameter $\eta^{B_0}$ and bins of width $c\delta$ under a random linear map $L:\mathbb R^d\to\mathbb R^m$. In a fixed orthonormal splitting take $Lx=x_N+T x_\Pi$ where $x_N$ denotes the coordinates of $(I-\Pi)x$ and $T$ has independent entries uniform on a fixed sufficiently small interval about zero. The number of bins costs at most $\eta^{-O(1)}\delta^{-m}$ by Cauchy–Schwarz over the unnormalized integrals. A pair in the same bin with $D\ge\delta$ must have $|\Pi n|\ge1/2$, since $c$ and the matrix norm are small. Its coincidence probability in $L$ is $O((\delta/D)^m)$ by conditioning on all columns except one where the difference of the projected coordinates is $\gtrsim D$. This leaves the cost $\eta^{-O(1)}D^{-m}$ on that pair. For $D<\delta$ use $\eta^{-O(1)}\delta^{-m}$ and no orientation requirement. These estimates apply to absolute values of kernel contributions **after** integrating the smooth pin volume; no random cut is made in the pin variables.

For fixed $x,a,x',y_0,\rho_0$, integrate in the conditional $a'$ law before imposing the necessary test (13). In the small-$K l D$ case of §1 the $\delta$-ball estimate bounds the contribution by $W K^{O(\epsilon)+o(1)}$. In case (5) the ball radius in (4) costs at most $(1+K l D)^m$ after ignoring fixed power losses. This is paid by (5) with a factor $(1+K l D)^{-1}$ to spare since $m\le(d-2)/2$. In the near-reflected case split $|B|$ into dyadic scales down to $1/(K l D)$, combining all smaller scales. Equation (11) and the second assertion of §5 bound the mass on each by

```math
 W K^{O(\epsilon)+o(1)} (1+K l D|B|)^m.
```

Equation (12) pays the final factor. Thus in every case, including the small case by increasing the polynomial loss, the remaining weight is at most

```math
       W K^{O(\epsilon)+o(1)}(1+K l D)^{-1}.
```

Remainders $O(K^{-M})$ absorb all polynomial counts by choosing $M$ large. For the very small case $D<\delta$, (4) alone suffices regardless of $n$.

Use the first-anchor $G$ insertion of [spectrum.md, §3](spectrum.md) to replace the pin centre by actual pin labels in (13). The resulting cost may be taken arbitrarily small in exponent. With (14), for $s>m+1$ the sum over $D_0\ge\delta$ costs

```math
 \lesssim W K^{O(\epsilon)+o(1)}
    \sum_{D_0} D_0^{-m}(\delta+lD_0) D_0^{s-1}(1+K l D_0)^{-1}
 \lesssim W K^{-1+O(\epsilon)+o(1)} .
```

For $D<\delta$ the cost is $O(W K^{O(\epsilon)+o(1)}\delta^{s-m})$ by the ball bound. This proves the desired volume estimate conditional on (14). As in [high-max.md, §3](../riem/high-max.md), reproduction by a low-pass at $O(K)$ changes the volume estimate into the squared pin estimate at cost $K^{d+1}$ times the largest conditional joint pin label mass at relative scale $\delta$. In particular the two gains are exactly the factor $K^{-1}$ and the retained source displacement factor $W$.
