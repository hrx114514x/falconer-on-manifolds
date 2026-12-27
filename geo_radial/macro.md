# Macro-plane choice, delayed horizontal information and joint history

This note closes the reduction to the endpoint incidence calculation (14) in [joint-history.md](joint-history.md). It uses [spectrum.md](spectrum.md) for the linear test. The phase is Euclidean distance, the placement and normalization of the powers are those in [high-max.md](../riem/high-max.md). We do **not** assume a power bound about all hyperplanes in the original angular law.

## 1. Exact reduction and inputs

Fix $d=5$ or $6$, or more generally $d\ge4$. Take $s,t>d/2$, and use an angular exponent $u>d/2$, decreasing it to a noninteger if necessary. The two spatial laws of source $x$ and pin $y$ have ball exponents $s,t$. The directional law at $x$ of $(x-y)/|x-y|$ on the good section of the pin law has cap exponent $u$. All three bounds are needed only down to $R^{-1}$ with subpower losses in the contradiction argument. Work on separated bounded patches. A pin also has a scalar label $\rho\in[1,2]$. The objective is the estimate (A) in high-max.md, with $G$ the good relation and with the plate hypothesis dropped.

In the proof below $m(\cdot)$ is the source mass profile, $H(\cdot)$ the **joint** $(y,\rho)$ mass profile. The letter $m_{\rm v}$ denotes the uncontrolled vertical dimension ($m$ in joint-history.md). For $d=5,6$ the only nontrivial case of the long-interval argument has $m_{\rm v}=1$. In that case (14), or the weighted version specified there, is required only for fixed numbers $a,g>0$, $a+g<1$, and some $s_1>d/2$ such that

```math
 m(v)\ \ge\ s_1(a+g)-m_{\rm v}(a+g-v)
                  \quad (a\le v\le a+g),\qquad
 g\le\frac{d-s_1}{s_1-m_{\rm v}}a .                                  \tag{15}
```

Here $a=-\log_R\lambda$, $g=\log_R K$, $l=R^{-(1-a-g)}$. The input laws are the two original selected marginal classes, including the restricted pin labels. The incidence uses the first source point $x$ and an independent anchor $x'$ from the same class; the displacement of the first anchor is conditional on $x$. There is no test on the second displacement in (14). Short intervals satisfying $g\le a$ need only the straight hyperplane estimate in spectrum.md. The subpower losses and an arbitrarily small fixed power loss in the incidence are allowed, provided they can be made smaller than the strict margin in the application below.

## 2. Choosing the macro-plane before the profiles

Suppose the oscillatory integral has an excess over the mass outside $G$ of at least $R^{-o(1)}$. Denote the pin space with its scalar label by $p=(y,\rho)$, and the weights by $f(x), b(p)$ of modulus at most one. Rotate by a common complex scalar of modulus one so the integral has that real excess. Consider the pointwise function of the pin

```math
 L(p)=\Re\int f(x)b(p)e^{iR\rho|x-y|}\,d\mu(x)-\mu\{x:(x,p)\notin G\}.
```

The set where $L$ is at least half its positive mean has pin mass $\ge R^{-o(1)}$. Every further subpower restriction on the pins therefore retains a subpower excess after normalization. This one-sided selection matters for the order of choices.

Among these pins choose, on a subsequence, the smallest integer $k$ for which a spatial affine $k$-plane $P=P_R$ captures pin mass $\ge R^{-o(1)}$ in a neighbourhood of radius $R^{-\tau}$ for some fixed $\tau>0$. We allow $k=d$. Restrict to those pins and normalize. On every fixed scale $R^{-\tau'}$, $\tau'>0$, the mass of the neighbourhood of **any** affine $(k-1)$-plane is at most $O(R^{-c(\tau')})$ for some $c(\tau')>0$. Otherwise a subsequence contradicts minimality. We will use this only at finitely many fixed exponents after choosing the limiting profiles. The estimate need not be uniform as $\tau'\downarrow0$.

The Frostman bound and a covering by balls give $k\ge t>d/2$. Let $P_0$ be the direction subspace of $P$. If $k-1<u$, then $x$ within $R^{-\omega}$ of $P$, $0<\omega<\tau$, has good-section mass at most $R^{-\omega(u-k+1)+o(1)}$, by covering the corresponding $(k-1)$-sphere by caps. We may then restrict sources to distance $\ge R^{-o(1)}$ from $P$. More precisely, take $\omega=\omega_R\downarrow0$ slowly enough that the preceding bound is negligible compared with the chosen excess, including all accumulated losses at this point. Caps at this radius are in the allowed range. The real contribution of a removed source point **minus the mass outside $G$ at that point** is at most its good-section mass. Therefore the surviving source mass is subpower from below and the normalized product retains a subpower excess. Subsequent subpower restrictions preserve the distance bound.

Take the exposed spatial map $\Psi$ and the associated projection $\Pi_x$ as follows:
* If $k-1\ge u$, take $\Psi(x)=P_{P_0}x$ and $\Pi_x=P_{P_0}$.
* If $k-1<u$, take $\Psi(x)=(P_{P_0}x,\operatorname{dist}(x,P))$ and let $\Pi_x$ project onto the span of $P_0$ and the unit normal from the closest point of $P$ to $x$.

Thus $D\Psi(x)$ is an isometry on the exposed space and vanishes on its orthogonal complement. The map is Lipschitz, and in the second case its derivatives of every fixed positive order cost at most $R^{o(1)}$ within polynomially small neighbourhoods of the retained support. Its number of coordinates $k_*$ satisfies $k_*\ge\lfloor d/2\rfloor+2$ unless this exceeds $d$. In dimensions five and six $k_*\ge d-1$. In dimension four $k_*=4$. In general $m_{\rm v}=d-k_*\le(d-2)/2$ and $s>m_{\rm v}+1$. All coordinates along moving planes are in orthonormal frames, and translations of any output chart keep it bounded.

## 3. Profiles and the meaning of activity

Use the regularization by mass records in maximal.md §1 on the two measures separately, adding the joint cells for $(x,\Psi(x))$ at all pairs of depths on the source side. Select one class pair with subpower mass and subpower excess over the complement of $G$ and renormalize the classes. Indeed these assertions follow by summing signed excesses over class pairs, using the subpower class counts and exceptional mass negligible compared with the original excess. The macro-plane and angular upper estimates retain only subpower additional factors. For clarity, with natural number $N=\log_2 R$ the depth $z$ below means $\lfloor zN\rfloor$. The limiting inverse log masses, divided by $\log R$, are

```math
 J(v,w)\quad\text{for }(x_v,\Psi(x)_w),\qquad
 m(v)=J(v,0),\qquad H(c)\quad\text{for }(y_c,\rho_c).
```

At fixed or varying depths the masses in the laws **before class selection** on cells meeting the selected classes are the displayed powers up to $R^{o(1)}$. The selected classes retain the upper bounds; light parents can be removed for lower bounds with any arbitrarily small prescribed fixed power loss. These statements follow just by recording the values rounded to log-mass bins on a mesh of step $1/\log N$, and discarding points where any finer cell has smaller mass than its parent divided by the number of possible subcells and by $R^{o(1)}$ with exponent tending to zero slowly enough. For a fixed nested pair of depths this loses at most that inverse loss, so the polynomial number of depth tuples is harmless. Monotonicity fills the mesh and yields Lipschitz limits by subsequence extraction. In particular $m$ is $d$-Lipschitz, $H$ is $(d+1)$-Lipschitz and $J(v,v)=m(v)$ by the bounded number of possible equal-depth image cells in each parent. Also $m(v)\ge sv$, $H(v)\ge tv$. The original-mass comparison implies that if $J(v,w)=m(v)$ with $w>v$, then in each occupied $v$-cell there are at most $R^{o(1)}$ possible occupied $w$-cells in the $\Psi$ coordinates. Indeed such joint cells are disjoint and lie in the parent.

Call $0<c<1$ active if, with $a=1-c$,

```math
                   J(a,a+h)>m(a)\quad\text{for every }0<h\le c.       \tag{16}
```

The passive points need not form intervals. Use the closure $S_*$ of the active points, adjoining zero. In any open interval of the complement, at each corresponding source depth $v$ there are arbitrarily small $h>0$ with $J(v,v+h)=m(v)$. This follows from monotonicity. Each such equality supplies the following facts, with the windows taken short enough relative to their positive left depths.

First, a parent of depth $v$ has at most $R^{m_{\rm v}h+o(1)}$ full spatial descendants meeting the chosen class at depth $v+h$. This follows from the preceding projected count and linearization of $\Psi$ inside the parent. The Taylor error is $O(R^{-2v+o(1)})=o(R^{-v-h})$ for $h<v$. Thus each projected cell lifts within the parent to a bounded number of transverse widths and at most $O(R^{m_{\rm v}h})$ uncontrolled widths. Consequently $m'(v)\le m_{\rm v}$ almost everywhere in the interval. Alternatively one can sum over a finite disjoint list of such windows losing arbitrarily little length, using Vitali, as in joint-history.md §5. In particular $1\in S_*$: otherwise $m(v)\le m_{\rm v}v$ for small positive $v$ in conflict with the Frostman lower slope.

Second, on an open gap $(j,c)$ with $0<j<c<1$, writing $a=1-c$, $g=c-j$, we have

```math
 m(v)\ge s(a+g)-m_{\rm v}(a+g-v)\quad(a\le v\le a+g).
```

This follows by integrating the derivative bound backward from $a+g$. The bound $m(a)\le da$ then implies (15) even with $s$ itself. The same lower comparison persists with any fixed $s_1<s$ when $c$ is increased a sufficiently small amount, with $j$ kept fixed, by the Lipschitz property of $m$. Indeed the right endpoint $a+g=1-j$ stays fixed, and the uniform slack $(s-s_1)(1-j)$ absorbs the extra uncontrolled piece. This is useful for a gap ending at a limit of active points.

Third, to apply the thin-curve assertion of joint-history.md §5 with anchor $x'$, use $\Pi_{x'}$ on all subwindows of the displacement scale. The map $\Psi$ may first be linearized at each **subwindow parent**, then its derivative replaced by the derivative at $x'$ acting on within-parent differences. The extra error is $O(R^{-a-v+o(1)})$ in spatial units for a parent at depth $v\ge a$, since all sources in this conditional draw are in the original $a$-cell. Take the subwindow lengths $<a/2$. After rescaling by $R^a$ this is precisely the fixed-projection count required for the displacement law. The missing lengths in finite Vitali selection can be arbitrarily small. An additional uncontrolled piece of length $\Delta$ at the start of the interval costs at most $R^{d\Delta}$ in the covering bounds, using trivial spatial subdivision.


## 4. An active endpoint supplies usable directions

Fix an active $c$, set $a=1-c$, take pin parent depth $j<c$, $j>0$, and set $g=c-j$. Use

```math
                \lambda=R^{-a},\quad l=R^{-j},\quad K=R^g,\quad\delta=1/K.
```

Draw $x_2$ independently of $x$ inside the same source $a$-parent, and use displacement $z=(x-x_2)/\lambda$ (the letter $a$ in joint-history.md denotes this vector). Parent masses are used with their class weights, not equally. On nonlight parents the conditional $\delta$-ball masses of $z$ given $x$ are at most

```math
      K^{\epsilon'} W,\qquad W=R^{-[m(a+g)-m(a)]},                       \tag{17}
```

up to subpower loss, from the actual upper bounds at the finest depth. Here and below discard as light those source parents of mass below $R^{-m(a)}K^{-\epsilon'}$, and pin parents below $R^{-H(j)}K^{-\epsilon'}$, costing $O(K^{-\epsilon'+o(1)})$ in the selected probability laws. Take $\epsilon'$ sufficiently small after the positive margins below. By activity, for any sufficiently small fixed $\epsilon>0$,

```math
                     \Pr\{|\Pi_x z|<K^{-\epsilon/8}\}\le K^{-c_1}
```

for some $c_1>0$. Indeed use the strict information gain in (16) at $h=g\epsilon/8<a/2$, and cover the corresponding $\Psi$-window by boundedly many cells of depth $a+h$, using the Taylor estimate on the $a$-parent. Choose $\epsilon'$ smaller than the gain divided by $2g$. There is no need for a minimum derivative of $J$ in the increasing variable.

For each remaining pair $x,z$, the mass of pins in $G$ with $|P_{e^\perp}z|\le 10 K^{-\epsilon}$ is power-small by the cap hypothesis. The mass with $|z\cdot e|\le 10 K^{-\epsilon}$ is also power-small. If $|P_{P_0}z|\ge K^{-\epsilon/3}$, the corresponding spatial pins in the $R^{-\tau}$-neighbourhood of $P$ are within $O(K^{-2\epsilon/3}+R^{-\tau}K^{\epsilon/3})$ of an affine $(k-1)$-plane in $P$. This follows by solving the one nonconstant linear equation on $P$, since $|x-y|\asymp1$. Choose $g\epsilon<\tau$. Use the power bound for this **fixed** smaller thickness in §2. If $|P_{P_0}z|<K^{-\epsilon/3}$, we must be in the enlarged projection case. The component of $z$ along the unit normal from $P$ to $x$ has magnitude $\gtrsim K^{-\epsilon/8}$, and the corresponding component of $x-y$ is $\ge R^{-o(1)}$. All other normal components of $x-y$ are $O(R^{-\tau})$. Consequently the small dot product is impossible. The two inequalities imply the actual lower bounds for $|u|,|v|$ in joint-history.md at the centre of the pin box, since the finite differences differ from the unperturbed ones by $O(\lambda)$ and moving the pin costs $O(l)$. Take $\epsilon$ sufficiently small compared with $a/g,j/g$.

We record the additional first-label restriction used in the [endpoint incidence lemma](../riem/pseudo.md). At each actual pin set

```math
                     n_0=P_{e^\perp} z/|P_{e^\perp}z|.
```

On the already retained triples, for fixed $x,z$ the angular law of $n_0$ in the pin variable has exponent $u$ and loss $K^{O(\epsilon)+o(1)}$ as in [spectrum.md, §2](spectrum.md). For all dyadic $\delta\le h\le1$ and dyadic $\delta\le D\lesssim1$ require

```math
 \mu\{x':|x'-x|\le D,\quad |n_0\cdot(x'-x)|\le h\}
                     \le K^{C\epsilon}h D^{s-1}.                       \tag{18}
```

This costs a power-small further mass on $G$, by (8) of spectrum.md, Markov's inequality and a union bound over $O(\log^2 K)$ pairs of scales. The left side is measured in the full selected source law (with subpower loss). For $h>D$ use the ball bound, and arbitrary radii in the indicated range follow by enlargement.

## 5. History inequality and the order of restrictions

Define the defect

```math
                  E(c)=H(c)+m(1)-m(1-c)-dc.
```

First we prove at any active $c$ that

```math
 E(c)\le E(j)\quad\text{for } \max(c/2,2c-1)<j<c.                    \tag{19}
```

We will then prove $E(c)\le E(j)$ across each complementary gap, including those too long for (19).

In both arguments suppose the opposite strict inequality with fixed margin. Partition the selected sources into $a$-parents $Q$ and the joint pins into $(j,j)$-parents $P'$ (here $P'$ denotes a cell, not the macro-plane). In joint rescaled coordinates $(Y,S)$ of a nonlight pin parent the conditional mass of each ball of radius $\delta$ is

```math
                 \le K^{\epsilon'+o(1)} R^{-[H(c)-H(j)]}.              \tag{20}
```

This requires no information on intermediate slopes of $H$.

Before Cauchy discard $x$ in each rectangle where its $G$-section in $P'$ has conditional mass smaller than $2K^{-\epsilon''}$, with $\epsilon''>0$ chosen very small after the preceding choices. Integrating the discarded amplitudes costs no more than the mass outside $G$ plus $2K^{-\epsilon''}$, with coefficient one on the complement. This leaves an $x$-only restriction in each rectangle. Apply Cauchy first in the pin measure and the source-parent weights, and expand the square. Up to taking an absolute value after the expansion we are left with an average over the pin parents of

```math
    \int d\nu_{P'}(y,\rho)\int f_{P'}(x,z)
             e^{iR\rho(|x-y|-|x-\lambda z-y|)}\,d\tau(x,z),            \tag{21}
```

where $\nu_{P'}$ denotes the conditional joint pin law, $\tau$ the law of $x,z$ just described, and $|f_{P'}|\le1$ includes the cut on both source samples. The pin factors disappeared under Cauchy.

For each $x,z,P'$ with the first source cutoff now require that the conditional pin probability of **all** the remaining first-label conditions (including $G$, (18), and the angular bounds of §4) be at least $K^{-\epsilon''}$. Failing this check costs a power-small amount in (21): the probability lost from the earlier $2K^{-\epsilon''}$ acceptance must be at least $K^{-\epsilon''}$, so multiply the already proved exceptional masses by $K^{\epsilon''}$ and choose $\epsilon''$ below all their powers. Thus this additional cut depends on $(x,z)$ and the parent only. It may be included in $f_{P'}$. In every subsequent nonnegative bound independent of the actual pin inside $P'$, we may insert an actual pin satisfying these tests by averaging against $\nu_{P'}$ at cost $\le K^{\epsilon''}$. In particular **no rough test of the pin is inserted into the smooth oscillatory volume integral**. The insertion is used only after the absolute kernel estimate.

In the short case $j>\max(c/2,2c-1)$ we have $l,\lambda\le\delta$. On expanding (21) about $y_0,\rho_0$ after removal of the constant term, the phase in $(Y,S)$ is the bilinear phase with centre frequency

```math
            K\left(-\rho_0\,P_{e^\perp}z/|x-y_0|,\ e\cdot z\right)
```

up to a power-small error $O(K(l+\lambda))$, with $e=e(x,y_0)$. Apply the frequency collision proof of spectrum.md §2. The only change is that the small-displacement check is now (16), the two angular checks come from §4 above, and the mass of the second conditional displacement is supplied at the **single** scale $\delta$ by (17). Consequently the squared Fourier volume of the inner integral on fixed enlarged pin boxes, averaged with the pin-parent weights, is at most $K^{-1+O(\epsilon+\epsilon'+\epsilon'')+o(1)}W$. For this assertion use the bilinear approximant, keeping the power-small Taylor error outside the norm comparison. Equivalently use the direct large-spectrum box count in spectrum.md §3 with (20) as the pin ball mass. The volume comparison by reproduction costs the squared factor $O(K^{d+1+\epsilon'+o(1)}R^{-[H(c)-H(j)]})$ by (20), since the remaining phase has bounded derivatives after division by $K$. Thus the main term in (21) is power-small whenever

```math
       d(c-j)-[H(c)-H(j)]-[m(1-j)-m(1-c)]<0,                          \tag{22}
```

taking the small parameters after this strict margin. This proves (19).

Consider now a gap $(j_*,c_*)$ in $[0,1]\setminus S_*$. Its right endpoint is $<1$, as shown in §3. Suppose $E(c_*)>E(j_*)$. Choose $j\in(j_*,c_*)$, strictly positive and very close to $j_*$, and take $c\ge c_*$ active sufficiently close to $c_*$ that (22) holds with, say, half of the gap margin. This is possible by closure, including when $c_*$ itself is active. Choose $s_1\in(d/2,s)$ in advance, also satisfying $s_1+u>d$. By §3, (15) holds at these choices. First arrange $d(c-c_*)$ negligible relative to the fixed gap margin, so the extra uncontrolled source slice in the curve counts is harmless.

Apply [joint-history.md](joint-history.md) to (21) with its **exact** phase. The displacement estimate (17) and the subwindow comparison in §3 give its §5 with any prescribed arbitrarily small loss plus $O(d(c-c_*))$ in exponents of $R$, even for a variable $\Pi_{x'}$; if necessary partition $x$ into a bounded number of pieces where the projection is within $1/20$ of a fixed one, before the volume squaring. The spatial incidence (14) there or its weighted form is applied with the actual-pin insertion explained above, using (18). Consequently the averaged squared volume bound is

```math
       K^{-1+O(\epsilon+\epsilon'+\epsilon'')+o(1)}
                    W R^{O(d(c-c_*))}
```

with a further arbitrarily small exponent allowed for the uncovered subwindows. The phase in the rescaled pin variables has derivatives of every positive order bounded by $O_j(K)$, so smooth Fourier reproduction and (20) give the same contradiction to (22) as above. This proves $E(c_*)\le E(j_*)$.

If $m_{\rm v}=0$ the projected counts force $m$ constant on the gap, and the source is actually frozen there. One may use the same argument with the zero-dimensional covering exponent, or the corresponding history argument of high-max.md with §4 above supplying the angular exclusions. The latter case uses the exact joint-frequency estimate with $W$ replaced by $1$, the omitted $\Delta m$ being negligible. For $d=5,6$ the only positive $m_{\rm v}$ used here is one.

Finally (19) extends by continuity to $S_*$ away from zero. At almost every point of this closed set the Lipschitz function $E$ is differentiable and its derivative is nonpositive, by the left comparisons. Across each complementary gap its change is nonpositive by the preceding argument. Integrating $E'$ on the closed set and adding the changes over the countably many gaps yields $E(1)\le E(0)=0$. This contradicts $m(1)+H(1)\ge s+t>d$.


**Interface to the conical estimate.** In (18) impose the same estimate also for the source measure immediately *before* mass-record class selection. This only adds a power-small discard. Indeed in (8) of spectrum.md one may take the sum of that probability and the selected probability as position measure, using the angular law only with the selected marginal (multiply the kernel by the corresponding Radon–Nikodym derivative, bounded by one). Both obey the ball bound with subpower loss. Hence the lower bounds used to count occupied cells in [pseudo.md, (4)](../riem/pseudo.md) refer to genuine measured masses on the right-hand side of the additional test. Taking $s_1$ in place of $s$ in that lemma, (15) is exactly its hypothesis (1) for $m_{\rm v}=1$, and (18) gives its test (2). The sign of (13) in joint-history.md is reversed from that note, which does not affect the absolute width condition. Thus [pseudo.md](../riem/pseudo.md) supplies (14) for dimensions five and six, with $s_1>2=m_{\rm v}+1$ as required. When $m_{\rm v}=0$ a complementary gap has $g\le(d-s)a/s<a$, so (19) needs only the short history argument near its endpoints. If $j<c/2$ in that case, use joint-history.md with $W=1$ as explained above, where $\lambda\lesssim\delta$ gives (14) directly.
