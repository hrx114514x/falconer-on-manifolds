# Cumulative tests remove the rectangle and exceptional-mass requirements

This is a stronger, qualitative version of the transfer in geodesic.md. It works on every chart in that proof, including the reversible Finsler case. It also applies to the Euclidean problem. It needs no rate in the radial projection preparation, at the price of only claiming absolute continuity. N denotes a depth, R=2^N; logs of masses here are to base 2. The angular shell rule, the six transitions and the two-depth potential refer to geodesic.md.

**Theorem.** Let S=d/2. Fix χ>0. There is ε_0(d,χ)>0 such that the following holds. Suppose μ_1,μ_2 are (S+χ)-Frostman probabilities on compact separated subpatches. Suppose Γ is a Borel set of positive product mass and on almost every one-sided fibre of Γ, in both orientations, the corresponding angular projection of the opposite probability restricted to that fibre satisfies a uniform Frostman bound of exponent S−ε_0. Then the pushforward of (μ_1⊗μ_2)|Γ by D is absolutely continuous. In particular its support has positive length. The angular hypotheses may use the unit tangent directions or the common eikonal parameter of §1. All smaller subrestrictions inherit the stated cap estimates.

The theorem also applies if, on almost every such fibre, the direction law gives zero mass to every Borel set of dimension below S. Indeed by the elementary bad-cap limsup argument these laws restrict to uniform (S−ε_0)-cap estimates on increasing good sets of full limiting mass. At dyadic radius r one can cover the centres of caps of mass >r^{S−ε_0} by O(r^{−S+ε_0}) caps of radius 3r by a maximal disjoint selection. The limsup has dimension at most S−ε_0. Test the actual direction of each pair at all sufficiently small dyadic radii, in both orientations, and use measurability and Fubini. For arbitrary caps meeting the restricted fibre, recenter at a retained point and enlarge by a factor two. Apply the theorem to each positive-mass piece.

**Parameters.** Choose β as in §6, then κ sufficiently small depending on d,β. Choose a mask parameter η sufficiently small depending on d,β,κ. Use a smaller graph parameter
 γ=βη/(100d),     δ=γ/10,
and then a regularization tolerance ρ_0 so small that C_d ρ_0<βδ/100, with C_d enlarged to cover the profile comparisons below. Take ε_0=η/2. These parameters stay fixed. Explicitly the final loss will be O_d(κ)+O_{d,β}(η/κ), so it can be made smaller than β/3. The separation of scales here allows a mask made at an older depth to provide all the smoothness and transverse widths required by the current graph estimate.

## 1. Compatible regularizations

For one starting law μ define on its positive-mass cubes
 r_j(x)=−log μ(Q_j(x)),    b_j(x)=r_j(x)−Sj.
Choose **one** partition of all nonnegative integer depths into consecutive blocks, starting at 0 and giving a block with first depth n length max(1,⌊κ(n+1)/2⌋). For each x and each block fix its representative to be the first minimizer of b_j(x) in that block. A block wholly contained in [0,N] has length at most q=⌈κN⌉, and the number of distinct blocks meeting [βN/(3d),N] is O_{d,β}(1/κ). This holds by geometric growth, including for a block starting just before the displayed interval.

At depth N form a family of disjoint classes with the following extra properties over §2 of geodesic.md. Each class records the representatives of all complete blocks up to N. A class profile f_N(j)=N m(j/N) satisfies
 |f_N(j)−r_j(x)|≤C_d ρ_0 N      (0≤j≤N)                                 (1)
at **every** retained point x. Thus for scales N′≤N and intersecting classes, the profiles on common depths differ by ≤2C_d ρ_0 N, and all representatives on complete old blocks coincide exactly. Equality is not needed for the model masses, only for the integer representatives.

Here is a construction. Discard the paths on which some 0≤i≤j≤N has r_j−r_i>d(j−i)+ρ_0 N. Each fixed pair of depths costs ≤2^{-ρ_0 N} by counting subcells of a parent, so this discards O(N²2^{-ρ_0N}). On surviving paths the nondecreasing sequence
 f_x(j)=min_{0≤i≤j}(r_i(x)+d(j−i))
starts at zero, is d-Lipschitz, and lies between r_j−ρ_0 N and r_j. Partition by bins of width ρ_0 N for its values on a grid of mesh ≤ρ_0 N+1 with O(1/ρ_0) depths, and by the recorded representatives. Take f_N from any representative path of that class, with linear interpolation. This proves (1), as well as f_N(j)≥(S+χ)j−O_d(ρ_0 N) by the initial ball bound. The number of classes is at most exp(O_{κ,ρ_0}((1+log N)^2)), since there are O_κ(1+log N) blocks, each with ≤N+1 representative choices.

For each class, prune its occupied cubes from depth N to 0, removing from the class all points in a cube Q whenever its current remaining class mass in Q is less than 2^{-ρ_0N} μ(Q). At each depth this costs ≤2^{-ρ_0 N} per class. Every surviving occupied cube retains this lower comparison because later removals either erase it entirely or leave it unchanged. After normalization the occupied cube masses equal 2^{-f_N(j)+O_d(ρ_0N)}. The total class discard is ≤2^{−ρ_0 N+o(N)}. This proves all mass-curve bounds used in geodesic.md with ρ_0 replacing σ. Null boundaries can be excluded by a common translate of the grid.

Use the same selection rule as §5 of geodesic.md except for the global blocks just chosen. For [a,t] of width >100q, the blocks entirely inside [a+q,t−q] have a consecutive union reaching within 2q of the ends. Choose the representative on which the current A is smallest there. It satisfies
 A_j≥ A_p−O_d(ρ_0)                                                       (2)
throughout this inner interval, by (1) and minimality of the raw representative in each block. All descriptor incidence and containment properties of §5 are unchanged. In particular the origin of any length L descriptor with anchor p contains [p−L,p+L] and supplies its parallel tests [g,p], p−L≤g<p.

## 2. A nested measure independent of the good set

Choose a large integer N_1 and let N_{m+1}=⌈(1+δ)N_m⌉. For sufficiently large N_1 this implies
 δ N_m/2 ≤ N_m−N_{m−1} ≤ δ N_m       (m≥2).
If necessary take N_1 larger than 2(1+δ)/δ². For each selected scale N make both regularizations and take the class-pair entry depth c_N of §6. It obeys βN/(2d)≤c_N<N/4. For two pairs of classes intersecting at both endpoints, N′ a strictly earlier selected scale, we have
 c_{N′}≤c_N.                                                             (3)
Indeed min_j N′ A^{old}_{j,c_{N′}}≤βN′. By (1), the same minimum for the new curves multiplied by N is ≤βN′+2C_dρ_0N≤βN. The last crossing at the current scale is consequently no earlier.

Use the extra [0,c_N] tests and both current lists M_j(c_N,N) as in §6, with the following parameters. At scale N use the mask widths, thresholds and derivative costs of §2 with η in place of σ, and a fixed smoothing budget J larger than C_{d,β}/κ+2/γ+100. Choose the constant herein after the step count below. Take the product Θ_N of the level-zero endpoint masks at the actual common parameter, set to zero on discarded classes. On Γ,
 ∫_Γ (1−Θ_N) d(μ_1⊗μ_2) ≤ 2^{-ρ_0 N+o(N)} + 2^{-ηN+o(N)}.               (4)
In fact the fibre cap losses on 2^{-N}≤r≤1 are bounded by C R^{ε_0}, absorbed in R^η, and the argument of §6 applies to the subprobabilities on Γ. Nothing requires Γ to be open, rectangular, or quantitatively approximable. Define
 Θ^{[m]}=∏_{i=1}^m Θ_{N_i},      λ_m=D_#(D^{−(d−1)/2} Θ^{[m]} μ_1⊗μ_2).
The definition of λ_m uses the full product, *without* 1_Γ. These are decreasing positive measures with limit λ_∞. By (4) and large N_1 a positive part of the original mass of Γ contributes to λ_∞. We can, in particular, replace Γ in this construction by any prescribed positive-mass Borel subrestriction.

## 3. Uniform Fourier estimate on the whole block

For N=N_m and every integer N_{m−1}<v≤N, we claim that
 ∫_{2^{v−1}≤|r|≤2^{v+1}} |λ̂_m(r)|² dr ≤ 2^{-c_0 N}                       (5)
for an absolute c_0>0 depending on the fixed parameters. To see this, expand the product into intersections of classes, fixing one history of class choices at each endpoint. There are at most exp(O_{κ,ρ_0,δ}((1+log N)^3))=R^{o(1)} such histories. On each use the probabilities of the newest normalized classes, multiplied by the separate spatial indicators of the preceding classes. These indicators are kept on the support of the symbols while the archived masks are needed. The current class weights are ≤1, so summing these estimates costs only R^{o(1)}. Empty histories can be dropped. All descriptor occurrences now number polynomially many in N.

At the outer conversion (A) use frequency v and a=0, with the actual individual mask differentiation costs max(1,2^l 2^{-50ηN′}) at their respective scales N′. For N′≥N/2 each cost is bounded by max(1,2^{N/2}R^{-50γ}), and for N′<N/2 it is ≤2^{N/4}, also within that bound for our parameters. Thus the conversion proof applies with nominal upper length N/2 and parameter γ, since N−v≤δN. At entry (B) take p=c_N and use the two current extra tests, whose widths dominate those with parameter γ. The degree bound incurs O_d(η) in the exponent. After taking the positive energies, remove the factors with anchors ≤c_N. By (3) all old extra tests [0,c_{N′}] have now been removed. Separate the two curves by Cauchy–Schwarz in r. Each single-curve state thus starts at [c_N,v], current base [c_N,N], carrying the archived lists M_j(c_{N′},N′) in addition to the current list, with all reached anchors deleted. The two symbols in this single-curve state come from duplication of one history, even if later restricted to different cells.

Here are the details which ensure that the longer list does not break the descent. In the **first angular episode**, allow these archived lists in addition to the current list, with all reached factors dropped. At a current start a≥c_N, every archived mask still present has anchor p>a and thus was constructed at N′≥βN/(2d). In particular its own derivative cost is at most max(1,2^l R^{-50γ}), and its parallel-test width is at least 2^{-p} R^{500γ}. We use γ in all oscillatory estimates, allowing O_d(η) in the exponent of (D) in every non-low step. If the longest remaining descriptor in a direct step is old, its origin [b_0,u_0] may start before c_N, but it still has
 b_0≤p−L,   p+L≤u_0≤N≤v+γN,   v−a≤2L.
These are the only interval facts used in the direct-step graph conditions of §5. The old parallel test [max(a,p−L),p] is present. Its bound 2^{N′ k^{old}(g,p)+O_d(η N′)} is ≤R^{k^{current}(a,p)+O_d(η)} by (1). All eligible candidate depth-p centres also belong to occupied old cells, since a nonzero symbol requires the spatial indicator of this whole history. The witness argument of (C) thus counts them using the old test, while the other mass bounds and normalizations keep the newest class. This proves the same direct estimate including when a normalized derivative of the old mask is used. Near estimates keep all unreached factors and preserve the history support. In a far step, every fresh test needed at the internal pairs is supplied by the newest nested list. After the positive stationary kernel bound one may discard the old restrictions, since the fourfold measure is bounded by the corresponding product of newest-class measures. This ends the first episode. All subsequent states are exactly those of §5 with the global representatives of the newest class, no archived factors, and γ replacing σ in the distinction between the low and high rows. The projection thresholds and smoothness in these steps are those of the current scale, with η. In the low row the coefficient is still R^{o(1)} as the model mass is unchanged.

For the potential argument, (2) gives an O_d(ρ_0) deficit in every comparison of a representative with a point of its inner interval. For an old origin the same is true in the newest profile by (1). In a direct step with such an origin, if k(a,p)≤C_d′ρ_0 the deficiency can simply be charged at that cost. Otherwise the minimizing i_0 in [a,p] is strictly before the old inner interval, which starts no later than b_0+2q (the old q is no larger than the current q). The argument of §6 applies and pays k(a,p) up to O_d(ρ_0), using the newest potential throughout. In particular one does *not* change to an old potential.

All representative anchors beyond c_N number O_{d,β}(1/κ) in total, *not per old scale*, by the global blocks and the exact agreement of their raw representatives on a history. The extra entry masks have already been removed. The count of the non-low steps in §6 is therefore O_{d,β}(1/κ) and the number of low steps is ≤1/γ. We take J accordingly. Thus (E) holds with initial [c_N,v] and error O_d(κ)+O_{d,β}(η/κ)+o(1). Its two potentials are at least 2β−O_d(1/N) even though v can be below N, since every retained depth ≥c_N has the required excess. Combining the two halves and the unchanged entry exponents gives
 −β+O_d(κ)+O_{d,β}(η/κ)+o(1)
as the exponent in (5), which proves it for the stipulated choices.

## 4. Absolute continuity without a deletion rate

Let K be a Schwartz function with Fourier transform smooth, one on [−1,1] and zero outside [−2,2]. Write K_j(t)=2^j K(2^j t). For m≥2,
 K_{N_m}*λ_m−K_{N_{m−1}}*λ_{m−1}
 =K_{N_{m−1}}*(λ_m−λ_{m−1})+(K_{N_m}−K_{N_{m−1}})*λ_m.
The L¹ norms of the first summands are summable, bounded in sum by ||K||_1 λ_1(ℝ) by monotonicity. For the second summands (5) and Plancherel give L² norm O(N_m^{1/2}2^{-c_0N_m/2}), hence their L¹ norms are summable on each bounded interval. Consequently K_{N_m}*λ_m converges locally in L¹. Its distributional limit is λ_∞ since ||λ_m−λ_∞||_{TV}→0 and K_{N_m} is an approximate identity. Thus λ_∞ is absolutely continuous.

If a null Borel set on the distance line had a positive-mass inverse image inside Γ, apply this argument using that inverse image intersected with Γ as the new good pair set. The positive mass retained by the decreasing weights would give λ_∞ positive mass on the null set, a contradiction. This proves the theorem.
