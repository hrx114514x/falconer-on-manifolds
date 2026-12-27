# Incidence on the true chord by two angular variables and a slow radial variable

This extends the incidence step in [pseudo.md](../riem/pseudo.md) for the maximal Fourier argument. It proves the form of (14) in [joint-history.md](joint-history.md) **with** the angular transversality $|\Pi(x'-x)|\ge|x'-x|/2$ already available from the random slicing there. Use this version only after that restriction. The main point is not to sum over radial boxes of the pin. The residual cone curvature couples those boxes to the radial variable of $x'$ with exactly the small coefficient needed.

Write $S=d/2$. Choose source and pin Frostman exponents $s,t>S$ and a direction exponent $u>S$ sufficiently close to $S$. They may be decreased when needed. Let $m_{\rm v}$ be the vertical count in [macro.md](macro.md), with $m_{\rm v}<S-1$. This note gives a sufficient numerical condition

```math
                         m_{\rm v}\le (S-m_{\rm v})^2.                    \tag{1}
```

For example the worst $m_{\rm v}=2,2,3,4$ in dimensions $7,8,10,12$, respectively, meet (1). In dimension twelve the strict exponent above $S$ is used to keep a positive margin in a boundary calculation. Smaller vertical counts are always permitted.

## 1. Input and the two resolutions

Let $\lambda=R^{-a}$, $K=R^g$ with $a,g>0$, $a+g<1$. Write $m(z)$ for the original source profile. In this argument we need

```math
 m(z)\ge s(a+g)-m_{\rm v}(a+g-z)\quad(a\le z\le a+g),\qquad
 g\le\frac{d-s}{s-m_{\rm v}}a.                                        \tag{2}
```

We also use the projected subwindow counts in §3 of macro.md on this source interval. A loss $R^\omega$ with $\omega$ arbitrarily small compared with the fixed margins is allowed in counts, including a sufficiently short uncontrolled piece at the start. The full source sample $x'$ to which we apply these counts is from the selected class before the conditional second displacement. We may restrict it to a projection patch on which the same orthogonal projection $\Pi$ is within $1/20$ of the actual exposed projections. The source anchor $x$ and its displacement $z$ have the first-label law of joint-history.md with the exclusions in macro.md. The actual pin $y$ (possibly carrying a scalar label as well) has angular cap exponent $u$ at fixed $x,z$ on the retained triples, with losses polynomial in $\eta^{-1}$ and $R^{o(1)}$, $\eta=K^{-\epsilon}$. This refers throughout to unnormalized laws. As in pseudo.md impose also its test (2) on the first labels. We may assume $D/2\le|x'-x|\le D$, $D\le\eta^{B_0}$ with $B_0$ sufficiently large, exactly as in the random slicing argument. All widths below can be enlarged by fixed factors or by fixed powers of $\eta^{-1}$ at such a cost.

Write

```math
 r=|x-y|,\quad e=(x-y)/r,\quad \xi=x'-x,\quad r'=|x'-y|,
 \quad n=\frac{P_{e^\perp}z}{|P_{e^\perp}z|}.
```

Let $c=\lambda |u_*|/2$ with $u_*=\lambda^{-1}(e-(x-\lambda z-y)/|x-\lambda z-y|)$, $w=u_*/|u_*|$. The incidence is

```math
                 X(x')=w\cdot\xi-c(r'-r).
```

On retained labels $|z\cdot e|,|P_{e^\perp}z|\gtrsim\eta$; decrease the cutoff constant if needed. We want the averaged mass of $|X|\le H$ for $K^{-1}\le H\le D$. Majorize this indicator by $O(H)$ times a dyadic sum of Fourier bands with cancellation, as in the frequency reduction of pseudo.md. Explicitly multiply the inverse transform of a smooth compactly supported Fourier cutoff with nonnegative inverse bounded below at unit arguments by $H^{-1}$ after scaling, and partition that Fourier multiplier smoothly. The **sum** majorizes after restoring a constant times $H$; the individual band integrals will be bounded in absolute value **after integration**. Each band has form $M\psi(M X)$, $1\le M\lesssim K$, with uniform Schwartz bounds and smooth Fourier support on a fixed annulus except at bounded frequencies.

If $M\lambda D^2\lesssim1$, use the exact identity $w=c e+\sqrt{1-c^2}\,n$ and the Taylor remainder for $r'-r$. It suffices to test the linear slab against $x'$ at widths $\gtrsim1/M$ by the first-label exclusion (18) in macro.md, since the error is $O(\lambda D^2)$. This bounds the band by $O(\eta^{-O(1)}R^{o(1)}D^{s-1})$. For the other bands put

```math
           M=R^v,\qquad N=MD,\qquad E=\lambda D,\qquad
           q=N E=M\lambda D^2\gg1 .
```

Dyadic endpoint roundings derivative bounds are all uniform; in particular $a\le v\le g+o(1)$. We can take $M\le K$ by a fixed choice of Fourier cutoff and top-frequency partition, or use adjacent scales with fixed factors.

Use polar coordinates $\xi=D b\zeta$ with $b\in[1/2,1]$. Let $\theta$ be dyadic, with $\sin\angle(e,\zeta)\asymp\theta$ for $\theta\gtrsim q^{-1/2}$, plus one terminal range $\sin\angle(e,\zeta)\lesssim\theta$ at $\theta\asymp q^{-1/2}$. Put $Q=q\theta^2$, with $Q=1$ up to constants in the terminal range. Thus $N\theta^2\gtrsim E^{-1}$ and $Q\ge1$ up to constants. Use a smooth partition and angular caps of diameter $O(\theta)$ on the two spheres, matching a cap near $e$ to caps near $\pm e$ on the other side. At each $\theta$ each cap has boundedly many partners and the multiplicity is bounded. We can split these caps further by a fixed polynomial in $\eta^{-1}$ whenever necessary. The contribution of angles with $|n\cdot\zeta|>1/2$ can be removed at arbitrary power cost by Schwartz decay since $N\gtrsim 1/E$ and $X/(Db)=\sqrt{1-c^2}n\cdot\zeta+O(E)$. Take a smooth cutoff allowing $|n\cdot\zeta|\le2/3$.

## 2. Anisotropic oscillatory bound

Fix $x,z$ in the first-label law. In the matched caps use angular coordinates scaled by $\theta$ (so the coordinate regions have bounded size) and unscaled radial variables $b,r$. Let $k=d-1$ be the angular dimension. With Lebesgue measures in these normalized variables, including smooth cutoff factors, the $L^2$ operator norm of the band kernel from the $(e,r)$ side to the $(\zeta,b)$ side is

```math
                 \lesssim \eta^{-O(1)} M (N\theta)^{-1}
                     (N\theta^2)^{-(k-1)/2} Q^{-1/2}.                \tag{3}
```

Also the normalized angular frequency on either side is $O(\eta^{-O(1)}N\theta)$ and the radial frequency is $O(\eta^{-O(1)}Q)$ in the smooth reproduction sense made precise in §3.

Here is a proof. Use $n$ as an angular coordinate in place of $e$, on the two branches given by the sign of $z\cdot e$. Indeed $e$ is the signed normalization of $P_{n^\perp}z$; the charts and their inverses cost fixed powers of $\eta^{-1}$. Equivalently one can retain $e$ throughout and use the uniformly invertible angular Jacobian with these losses. Change the Fourier variable in $\psi$ by the positive factor $b\sqrt{1-c^2}$ so the phase takes the form $N\tau F$ with $\tau$ in a compact annulus and

```math
 \begin{split}
 F &= n(e)\cdot\zeta
       - E\, \frac{c/\lambda}{\sqrt{1-c^2}}\,
               \frac{b\,[1-(e\cdot\zeta)^2]}{r'+r+Db\,e\cdot\zeta}.
                                                                    \tag{4}
 \end{split}
```

This follows by rationalizing $r'-r-Db\,e\cdot\zeta$. In the normalized angular charts all fixed derivatives of $1-(e\cdot\zeta)^2$ are $O(\theta^2)$, up to the allowed powers, using the vanishing to order two at coincident or opposite angles. On fixed compact ranges of $r,b$ we have

```math
 (c/\lambda)(1-c^2)^{-1/2}= |P_{e^\perp}z|/(2r)+O(\eta^{-O(1)}\lambda)
```

with the same derivative control. Therefore all derivatives of the error $F-n\cdot\zeta$ are $O(\eta^{-O(1)} E\theta^2)$ on these charts. In the nonterminal ranges

```math
       \frac{\partial_r\partial_b F}{E\theta^2}
       =\frac{|P_{e^\perp}z|}{2r^3}\frac{1-(e\cdot\zeta)^2}{\theta^2}
                       +O(\eta^{-O(1)}(\lambda+D)),                  \tag{5}
```

bounded below by $c_0\eta$ after the choice of $B_0$. The Fourier amplitude, including all cutoffs, has all fixed derivatives bounded by fixed powers of $\eta^{-1}$.

Write $\tau=\tau_1+\tau_2$ with an extra compactly supported smooth weight of integral one in $\tau_1$ and take the operator from $(n,r,\tau_1)$ to $(\zeta,b,\tau_2)$. Integrating the output in $\tau_2$ and lifting the input constantly in $\tau_1$ on bounded intervals costs only a fixed factor. Work in sufficiently small coordinate rectangles of sidelength a fixed power of $\eta$ about a pair of centres, taking an angular basis at the input centre with first derivative in the projection of the opposite centre, and likewise at the output centre. Denote the normalized angular variables by $\alpha=(\alpha_1,\bar\alpha)$ and $\beta=(\beta_1,\bar\beta)$. Then for the phase $(\tau_1+\tau_2)F$, the mixed matrix with rows $(\tau_1,\alpha_1,\bar\alpha,r)$ and columns $(\beta_1,\tau_2,\bar\beta,b)$ has bounded derivatives and inverse of size at most fixed powers of $\eta^{-1}$ **after dividing its columns by**

```math
                         \theta,\ \theta,\ \theta^2,\ E\theta^2      \tag{6}
```

respectively, with $\theta^2$ repeated $k-1$ times. For the flat part $n\cdot\zeta$, the first two pivots before scaling have sizes comparable to $\theta$ since $|n\cdot\zeta|\le2/3$. Its mixed angular block on the $k-1$ directions perpendicular to both centres is $\theta^2\tau$ times an orthogonal matrix. At the centres the two first derivatives in these perpendicular directions vanish. The remaining entries in the scaled matrix are bounded even off the centres in the indicated rectangle: the first derivatives of the flat part in the perpendicular directions are $O(\theta^2)$ there by smoothness and their centre vanishing. For the error in (4) the scaled corrections in all but the last column are $O(\eta^{-O(1)}E)$. In the last row the flat part vanishes, and (5) supplies the last pivot. The inverse bound at the centre persists on the small rectangles by the derivative bounds. This verifies (6).

In the operator times its adjoint, integrate by parts in the input variables. If the output variables differ by $v$, the input gradient difference is bounded below by a fixed power of $\eta$ times the norm of $v$ weighted by (6), by integrating the mixed matrix on the segment and using its small variation after normalization. All higher input derivatives of the phase difference obey the corresponding upper bound with inverse-power losses. With the frequency restored, the kernel is bounded by

```math
      C_j\eta^{-O_j(1)}(1+N|\operatorname{diag}(6)v|)^{-j}.
```

Integrate this bound in the output variables for one fixed $j>d+2$, use Schur and take a square root. This gives (3). If the angle range is terminal, simply fix both radial variables and use the first $k+1$ columns and rows, which do not require (5). The bounded radial intervals then cost only a constant by Cauchy–Schwarz and $Q\asymp1$.


## 3. Passing to the two measures

In fixed normalized charts we may replace either measure by its smooth rectangular frequency truncation at $A N\theta$ in the angular coordinates and $A Q$ in the radial one, with $A=\eta^{-C}$, for a sufficiently large fixed exponent. Indeed the normalized kernel, including smooth chart cutoffs and after extraction of $M$, has mixed derivative bounds

```math
 C_j\,\eta^{-C_0(j+1)}(N\theta)^{j_1}Q^{j_2},\qquad j_1+j_2=j
```

with $j_1$ angular and $j_2$ radial differentiations in the two factors together. This follows from (4) after the change of frequency variable, since any nonempty group of derivatives containing a radial derivative of $F$ costs $O(\eta^{-O_j(1)}E\theta^2)$, while any nonempty group on just the angular coordinates costs $O(\eta^{-O_j(1)}\theta)$. The elementary normalizations involve only smooth scaled charts, products, square roots, and division by quantities bounded below by fixed powers of $\eta$, so one can take $C_0$ uniform in $j$; smooth cutoffs on the small rectangles have the same type of bounds. Outside the enlarged Fourier box integrate by parts in a coordinate maximizing the frequency divided by its indicated scale. The $L^1$ norm of the Fourier tail is smaller than $R^{-T}$ for any fixed $T$ by choosing $j$ after the other exponents. The volume of the basic Fourier box is at most a fixed power of $R$, while each successive derivative gains a fixed positive power of $\eta$. This argument can be done on the kernel simultaneously in all input and output coordinates. When using the untruncated operator against the resulting functions insert a smooth cutoff in each factor with value one on the original kernel support, so that (3) applies without boundary terms.

The squared $L^2$ norm of each truncated measure of mass $m_i$ is at most

```math
                 \eta^{-O(1)}(N\theta)^k Q\,m_i\, v_i,
```

where $v_i$ bounds its original mass in a normalized angular ball of radius $(N\theta)^{-1}$ and radial interval of length $Q^{-1}$. This follows by the kernel estimate for rectangular Schwartz convolution, or by bounding the $L^\infty$ norm by a sum over enlarged boxes and using the $L^1$ norm. Polynomial chart distortions and fine subpartitions cost only powers of $\eta^{-1}$. The pin-side bound is

```math
                      v_y\lesssim \eta^{-O(1)}R^{o(1)}N^{-u},          \tag{7}
```

since the angular aperture is $O(1/N)$ in physical coordinates and the first-label law has the cap bound at fixed $x,z$. The inverse angular branches are controlled as in §2. The radial interval on this side costs nothing.

On the $x'$ side the corresponding physical window is part of a straight tube of radius $O(1/M)$ and length $O(D/Q)$, with axis $\zeta$ satisfying $|\Pi\zeta|\ge1/2$ for the original points being counted. Therefore

```math
                 v_{x'}\lesssim R^{\omega+o(1)}
                    \left(1+\frac{D}{Q\lambda}\right) R^{-m(v)}.       \tag{8}
```

To check (8), the window meets $O(1+D/(Q\lambda))$ cells of diameter $\lambda$. Within each cell the axis projects inverse Lipschitz to the local exposed coordinates. Use the curve-count argument of joint-history.md §5 from source depth $a$ to $v$, ending at physical scale $1/M$. Every covered subwindow uses the projected descendant counts; in each fine projected cell a bounded-length multiple of the final radius covers the associated axial segment. Gaps of total normalized length $\epsilon'$ cost $R^{d\epsilon'}$. If $v$ is inside a selected subwindow, stopping there uses no worse projected bound. This proves (8), since $v\le g\le a+g$. In particular the extra cost is just for the $\lambda$-parents of the **short radial piece**, not those of a full line. A ball meeting a cut measure can always be centred instead on an actual retained point with a fixed enlargement, so transversality of the direction is available.

Multiplying the two truncated $L^2$ bounds and (3), summing over the matched angular sectors by Cauchy–Schwarz, and using the total pin mass at most one and the $x'$ annular mass $O(D^s)$ gives the following squared upper bound for the absolute value of the band integral, conditionally on $x,z$:

```math
 \begin{split}
 &\eta^{-O(1)} R^{\omega+o(1)}
 M^2 (N\theta)^{-2}(N\theta^2)^{-(k-1)} Q^{-1}
 (N\theta)^{2k}Q^2 D^s N^{-u}
       (1+D/(Q\lambda))R^{-m(v)}\\
 &\hspace{10mm}=
 \eta^{-O(1)} R^{\omega+o(1)}
 M^{d-u}D^{d-2-u+s}(Q+D/\lambda)R^{-m(v)} .                            \tag{9}
 \end{split}
```

Fixed multiplicity factors, including polynomially many extra charts in $1/\eta$, are incorporated. All integrals used here are linear in the pin subprobability and in the $x'$ law. Hence the bound is uniform for subprobabilities arising from the first-label tests and arbitrary pin weights of modulus at most one; those tests do not depend on $x'$. On the second side the angular restriction and annular restriction at fixed $x$ are harmless because they just restrict its own positive measure. No weight depending jointly on $y$ and $x'$ can be inserted here.

## 4. Profile payment

Since $Q\lesssim M\lambda D^2$, the factor $Q+D/\lambda$ in (9) is $O(R^{\max(v-a,a)})$. As $s,u\ge S$ we have $d-u\le S$, and $u$ can be chosen $\le s$. It is enough to bound

```math
                      Sv+\max(v-a,a)-m(v)
```

by a negative constant at all the high bands. By (2)

```math
 m(v)-S v\ \ge\ (s-S)v+(s-m_{\rm v})(a+g-v)\ \ge\ (s-m_{\rm v})a .
```

The last quantity is strictly larger than $a$, and is strictly larger than $g-a$ since

```math
 \frac{g-a}{a}\le\frac{d-2s+m_{\rm v}}{s-m_{\rm v}}<s-m_{\rm v}
```

by (1) and $s>S$. Choose the subwindow loss $\omega$, and then the polynomial-in-$\eta$ loss, smaller than this margin. The square root in (9) gives at least the weight $D^{S-1}$ in the sense of an upper bound, because $s\ge u$. This is summable against $D^{-m_{\rm v}}$ as $S-1>m_{\rm v}$. If the uniform slack is needed only for an uncovered initial piece of the source interval, take its length sufficiently small after choosing fixed positive $a,g$ and a slightly decreased $s>S$. Summing the polylogarithmically many frequency bands and angle ranges, multiplying back by $H$, and integrating the first labels proves the weighted form of (14) in joint-history.md. At the smallest $D$ the case of small $M\lambda D^2$ is already covered by the linear test.

**Scope.** This replaces the incidence step in [macro.md](macro.md) in any dimension where (1) holds for the chosen plane and $m_{\rm v}<S-1$. With $k_*=\lfloor d/2\rfloor+2$ the worst case $m_{\rm v}=d-k_*$ gives dimensions $7,8,10,12$ beyond the cases treated there. It does not remove the numerical restriction for still larger $m_{\rm v}$.
