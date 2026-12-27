# A dimension-dependent further bound by random linear projection

Assume $d\ge4$, $s,t>d/2$. Set $m=\lfloor d/2\rfloor+1$. The estimate and pinned Fourier conclusions in [maximal.md](../riem/maximal.md) hold under the sufficient condition

```math
                        s+\frac{m+1}{m+2}t>d.                         \tag{5}
```

In particular the same-set critical value for this argument is $d(m+2)/(2m+3)$. More generally one may take $m=\lfloor u\rfloor+1$ for any noninteger $d/2<u<\min(s,t,d-1)$ such that $m\le d-2$. To see that $m$ can always be taken as in (5), take $u$ sufficiently close to but strictly above $d/2$. The noninteger choice is convenient for the newer projection theorem.

**Linear ingredient.** The local gain in the two linear tests may be taken as

```math
       B(p)=\max\left\{p-1,\min\{p,(p+u)/2,m\}\right\}.
```

Only $u<p<m+1$ needs proof, since for $p\le u$ the elementary cap average suffices, and for $p\ge m+1$ the trivial tube estimate suffices. Use random projection to dimension $m+1$ followed by the [18 December Bright–Ren–Wang Theorem 15](https://arxiv.org/pdf/2612.31315#page=7) as in the local linear estimate of [max-three.md](max-three.md). The exponent there is $\beta_{m+1}(p,u)=\min\{p,(p+u)/2,m\}$ by their formula (5) and $u>m-1$. This use of projection concerns only the linear tests.

Here are details of the reduction. Suppose that at scales $\delta\downarrow0$ one has point and direction probabilities $\alpha,\xi$ in the original dimension with ball exponents $p,u$ and losses $\delta^{-o(1)}$ down to scale $\delta$, such that a chosen family of at most $\delta^{-B(p)+\omega}$ parallel tubes of width $O(\delta)$ at each tested direction captures total incidence mass $\delta^{o(1)}$ or more. The fixed $\omega>0$ is the proposed exponent slack. Use a Haar orthogonal projection $L$ to dimension $m+1$ with the directions sent to $Lw/|Lw|$. Ignore null images of directions, which have zero expected mass. The average pair proximity mass of the projected points at any dyadic radius $\delta\le r\le1$ is $\lesssim\delta^{-o(1)}r^p$: for point pairs at distance $\rho$ use probability $\lesssim\min(1,(r/\rho)^{m+1})$, then sum dyadic annuli. For directions one similarly has $\lesssim\delta^{-o(1)}r^u$. In fact for two unit directions with angular separation $\rho$ modulo antipodes, write one as a linear combination of the other and a perpendicular unit vector. Conditional on the image of the first direction, the perpendicular vector is uniform under the remaining rotations. Projection onto the $m$-space in the target perpendicular to $Lw$ therefore costs $\lesssim\min(1,(r/\rho)^m)$, as required. The elementary sphere bounds here follow by integrating in $m$ orthogonal coordinates; the small-radius density is bounded and the range of radii larger than a fixed constant is trivial.

Sum these pair estimates over the scales after division by $r^p$ or $r^u$ respectively. Choose one projection for which both sums are subpower. Removing a set of mass negligible compared with the retained incidence makes every remaining point and direction obey the corresponding ball estimate with subpower loss, by Markov and enlarging around retained centres. The tested direction labels can remain distinct after projection even if their projected values agree: the argument uses only masses, and each original tube projects into a tube of the same width along the projected direction. Apply the sampling proof of [max-three.md](max-three.md) in dimension $m+1$; one may pick separated direction representatives as the cap mass bound controls multiplicities. A common Borel superset of exceptional directions follows by rounding the original anchors as in [radial.md](radial.md). This proves the stated linear gain.

As there, no power cancellation then forces

```math
 A+\ell+B(b)\le d,\qquad B(A)+B(b)\le d-1
```

in the notation of maximal.md. In fact just the first obstruction and $0\le\ell\le1$ imply the assertion. For all $b\in[0,d]$,

```math
 \ell+b\le \frac{m+2}{m+1}\bigl(\ell+B(b)\bigr)
```

need not hold when $\ell=0$. Instead use the second obstruction whenever $A\le u$. If $A\le u$, $d-A\ge1+B(b)$, so

```math
 \frac{\ell+b}{d-A}\le\frac{1+b}{1+B(b)}\le\frac{m+2}{m+1}.
```

For $b\le u$ the last ratio is one; for $b>u$ it increases on the branch $(b+u)/2$ and the constant branch, and decreases on the branch $b-1$, with maximum at $b=m+1$ (the crossover to the constant branch is $2m-u<m+1$). If $A>u$, the second obstruction implies $B(b)<d-1-u<u$, so $b<u$, and the first gives $\ell+b\le d-A$. Integrating over the profile interval proves the contradiction to (5).

The preparation uses the $u$-angular estimate of [radial.md](radial.md). On crossing the integer $m-1$ this invokes exclusion of $m$-planes, available for diffuse pairs by [plates.md](../riem/plates.md). On the remaining smooth parts use the transverse argument of [pinned.md](pinned.md) at exponent $u$. On double tangencies $m+1\le d<s+t$ gives the classical estimate of its §5. This suffices for the countable positive-restriction conclusions as in maximal.md.
