# Irregular level sets of pin positions

Here is a way to use [foliated-pins.md](foliated-pins.md) without assuming a given differentiable foliation. Write B(E) for the set of pins from which the distances to a compact source E have zero length. Work in a small smooth reversible chart as before and put a=dim_H E>1. All arguments apply also to a fixed real C¹ delay on the source.

Suppose a set K of pins carries a real function P and covectors q_y of positive norm, with a uniform upper support condition

```math
             P(z)-P(y)\le q_y(z-y)+C|z-y|^2 \qquad(y,z\in K).
                                                                    \tag{1}
```

Assume K and the data are Borel. Then

```math
            \dim_H(B(E)\cap K)\le d-a+\dim_P P(K).                    \tag{2}
```

One may use countably many pieces, allow a common modulus o(|z−y|) in place of the quadratic term on each piece, or reverse (1). No uniqueness of a supporting covector is required.

Indeed if (2) fails, take a pin Frostman law of exponent t>d−a+dim_P P(K) on a compact subset of the exceptional pins. By Lusin's theorem restrict to a compact subset of positive mass on which q is continuous. Use (1) in both orders. Uniformly on this compact subset

```math
 |P(z)-P(y)-q_y(z-y)|\le |z-y|\big(C|z-y|+|q_z-q_y|\big).
```

Thus P and q are a Whitney C¹ jet there. The C¹ Whitney extension theorem gives a real C¹ extension with differential q along this set. Shrink around a support point to get a submersion. Now the local level estimate in foliated-pins.md, with s<a sufficiently close to a, gives a contradiction. This argument requires only a single supporting covector at each pin, even if P has many supports and is nowhere differentiable in the ambient sense at the chosen pins.

Consequences, all in the given coordinates:

* On the boundary of any closed convex body one has the exceptional-dimension bound d−a. Take P constant and q a unit inward supporting normal. The conclusion also holds on the set of points of a closed set K admitting an exterior tangent ball of positive radius. If z₀ is the ball centre at y then |z−z₀|²≥|y−z₀|² on K. Use q_y=y−z₀ and P constant in (1).
* Let A be an arbitrary nonempty closed set in Euclidean coordinates, and put ρ(y)=dist(y,A) with the coordinate Euclidean distance. For any Borel set of positive levels J,

```math
              \dim_H\big(B(E)\cap\rho^{-1}(J)\big)
                         \le d-a+\dim_P J .
```

Indeed P=ρ²/2 and q_y=y−z_y for any nearest point z_y∈A obey (1) with C=1/2, by comparing at z with the same nearest point z_y. Squaring preserves the required packing upper bound by countable bounded localization. The statement includes the entire multiple-nearest-point locus at the chosen levels. In particular each individual positive-distance surface has the same bound as a smooth hypersurface.
* More generally let P be the minimum of a continuously parametrized compact family of C² functions with jointly continuous derivatives through order two on the chart, and take the pins where at least one minimizer has nonzero gradient. On any Borel subfamily of such pins the bound (2) holds. Apply Taylor to a minimizer at the first point. On compact subcharts Hessian bounds are uniform.

For the measurable choices in these examples first localize to compact parameter sets and closed conditions, including a fixed positive lower bound on covector length or radius. For tangent balls one can shrink the radius along the normal to a smaller positive rational radius, keeping tangency and the open ball disjoint from K. For nearest points in bounded pin regions one may restrict to a fixed bounded closed part of A. For a compact parameter set with closed admissible graph over a compact pin set, the pins having an admissible parameter in any given closed subcell form a compact projection. Repeatedly select the first admissible child in a nested sequence of finite closed covers of diameters tending to zero. The limit is a Borel admissible parameter. This supplies the selections used above.

The Euclidean condition on the auxiliary level-set description does not require the distances **to E** to be Euclidean. Conversely, if the auxiliary function is distance to a compact set in a smooth local metric and the candidate nearest points are all in the same convex normal chart, work on compact sets separated from that target. The distance branches there are smooth with nonvanishing gradients and uniformly bounded Hessians, so the last minimum-family argument applies directly.
