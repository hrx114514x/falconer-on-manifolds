# Further half of the coarse width in the high band

This increment for [vertical.md](vertical.md) keeps the single scalar frequency variable of a band as an input in [butterfly.md](butterfly.md). In the notation of that application, with $r=m_{\rm v}$ and $w=-\log_R D$, replace the gain $\mathcal G$ in (7) by

```math
                        \mathcal G+\tfrac12(a-w)_+ .                 \tag{1}
```


Indeed write $\psi(MX)$ as the integral of $\widehat\psi(\tau)\exp(iM\tau X)$ on a fixed compact annulus and include $\tau$ as an extra coordinate on the displacement side of the operator. Use the same phase normalization $Q=MD$, same complementary tree levels on both sides and phase $\tau\Phi$, $\Phi=X/D$. The measure of the finest input cell gains the factor $Q^{-1}$ from Lebesgue measure in $\tau$, with any bounded amplitude. In the tree bound the following two cases replace the local matrix estimate.

* At second spatial depths at or beyond $a$ fix the scalar child label and use the original $r$-rank estimate. Summing over the scalar labels costs $O(L^{1/2})$ in operator norm, by Cauchy–Schwarz on disjoint input columns of a block of scale ratio $L$.
* At second spatial depths strictly before $a$, the output children range in all $d$ coordinates without a projected restriction. The mixed matrix between the $r$ input normal directions plus $\tau$, and these $d$ coordinates, has rank $r+1$ with quantitative minor bound. In fact, in physical normalized output coordinates the new row from $\tau$ is $n+O(\lambda\eta^{-C})$, while the other rows up to invertible input changes are the images of the vertical directions by $\tau(I-ee^T-nn^T)/|P_{e^\perp}z|+O(\lambda\eta^{-C})$. The latter are independent by (5) of vertical.md and their main terms are perpendicular to $n$. The inverse output chart in (6) preserves quantitative rank. On sufficiently small patches choose $r+1$ output coordinate columns exhibiting this minor. Keep the other $d-r-1$ output coordinates fixed for the sampled estimate, then sum the disjoint output slabs in square. The cost is $O(L^{(r+1)/2}L^{(d-r-1)/2})=O(L^{d/2})$, up to the usual inverse powers of $\eta$ and subpower losses. There is **no** $L^{1/2}$ cost from the extra scalar coordinate in these blocks.

Split a block crossing the depth $a$ at that endpoint. The frequency derivative of a mixed difference is bounded exactly as required for the normalized transfer in butterfly.md, since $\Phi$ has bounded output derivatives in the normalized patch and $\tau$ is in a compact annulus. Thus the one additional factor $Q^{-1/2}$ from the cell masses cancels the first type of loss and saves the second type over total width $(a-w)_+$, proving (1). This does not require a nondegenerate augmented matrix restricted to vertical directions on both sides.

For the additional even-dimensional case in [pins.md](../riem/pins.md), $d=2S$, $r=S-1$, $s=S+\delta$, $z_0=s-r=1+\delta$, the angular–radial regime reaches $v\le(1+z_0)a$ since $s+u>d$. For $w\le a$ the new sufficient strict condition is

```math
        (r+2z_0-2)(1+z_0)>2(d-s)-1,
 \quad\text{equivalently}\quad
        \delta^2+(3+r/2)\delta>1/2.
```

The coefficient of $w$ in the lower bound decreases by one but remains positive. For $w>a$ we necessarily have $v>3a$, and the previous bound is sufficient there for $r\ge2$. At $w=a$ it is positive from the positive $w$ coefficient and the new condition; at $w=(v-a)/2$ it follows by the increasing affine bound in pins.md starting at $v=3a$ when $1<z_0\le2$. The case $r=1$ uses the earlier low-band argument. The proof of positive pinned Fourier dimension for equal dimensions does not need this increment.
