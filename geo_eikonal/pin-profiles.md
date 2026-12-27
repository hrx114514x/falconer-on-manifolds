# Nonregular pins with complementary branching profiles

This note gives a criterion which has no packing regularity requirement on either side. It can treat regular pins as a limit case but is aimed at pairs of very irregular measures. Work locally as in [geodesic.md](geodesic.md), including the smooth reversible strongly convex Finsler case. Use also the quantitative directional preparation of [radial.md](../geo_radial/radial.md) and [plates.md](../riem/plates.md). The letters x,μ denote sources and y,ν denote pins. We use the fixed-radius ball inflation idea of [Liu](https://arxiv.org/abs/2603.15328) as formulated in [pinned.md](../geo_radial/pinned.md), and the scale profiles of BIY, Wang and [Gan–Liu–Wu](https://arxiv.org/abs/2610.05015). The new points are a test using *both* actual profiles, with quantitative mass information above the Frostman floor, and a history argument turning eventual compatibility at individual pairs into absolute continuity even without a rate of convergence.

Suppose μ,ν have ball exponents s,t>d/2 respectively, and choose nonintegral
 d−s<u<min(s,t,d−1).
Write p_x(j)=−log₂ μ(Q_j(x)) and q_y(j)=−log₂ ν(Q_j(y)) using a fixed dyadic coordinate grid. Work off null cells. Let ε>0 and J a fixed integer. For each N, allow every chain
 0=a_0<a_1<…<a_m≤N,   m≤J,     l_i=a_{i+1}−a_i,
with nonincreasing lengths and
 l_i ≤ N−a_{i+1}−ε N.                                                   (1)
The empty chain is permitted. For integers 0≤l≤N put
 L_x(l)=max(ul, max_{0≤j≤l} (p_x(j)−j)).
Define for each [a,b] in a chain
 G_{x,y}(a,b)=max\{q_y(b)−q_y(a)−(b−a),
           min_{a≤j≤b}(q_y(j)−q_y(a)+L_x(b−j))\}.
Optionally replace G by the maximum of sums of these G over partitions of [a,b] into ≤J integer subintervals, with *no* scale or order constraints on that partition. Define P_N(x,y) as the maximum of the sum of the gains G over the allowed chains.

**Claim.** On the Borel relation
 B={ (x,y): liminf_N (p_x(N)+P_N(x,y))/N > d }
the map (x,y)↦(y,D(x,y)) sends μ⊗ν restricted to B to a measure absolutely continuous with respect to ν⊗dt. One may take the union of these relations over rational ε>0 and all integers J, and over admissible rational u. Thus even one positive product-mass compatible relation implies positive length at a positive measure set of pins. For ν-almost every pin the conclusion holds for *every* positive-measure further restriction inside its section. The same proof works if μ and ν are initially carried on separated compact patches with the angular preparation of [pinned.md §1](../geo_radial/pinned.md) restricted to Γ and one wants the assertion on B∩Γ.

Unchanged formulas under a restriction mean the following. After any fixed positive restriction of either of the measures separately, its raw log masses agree with the originals up to o(N) uniformly over j≤N at almost every retained point. Indeed on cells where the relative mass of the restriction is smaller than 2^{-τj}, the restricted mass totals ≤2^{-τj}; sum over j and send τ to zero. All profile tests with a fixed positive margin therefore persist. This allows the reductions to separated products, diffuse parts and smooth strata in [pinned.md §5](../geo_radial/pinned.md). They give the required quantitative preparation on a countable cover up to null sets, except on the tangent-tangent locus which has the unconditional pinned conclusion there. Since s+t>d, the latter calculation applies. If a chart change is needed, use a fixed working grid on each product; for two grids related by a fixed bi-Lipschitz map, every cell meets boundedly many cells at the same depth on the other side. The same summable comparison shows agreement up to o(N) at almost every point.

## Estimate for one scale

It suffices to consider any fixed positive liminf margin. Let γ>0 be small enough for the following argument, say that p_x(N)+P_N(x,y)≥(d+6γ)N eventually on the part under discussion. Choose positive σ,ξ,δ much smaller than ε and than γ/(1+J)^2, with constants depending on d. Use the prepared relations Γ_N,G_N,Γ of pinned.md §1 with power-small total variation errors, angular u-cap bound of loss R^σ and rectangle count ≤R^{2ξ}, R=2^N. At each scale make the two compatible regularizations of [archive.md §1](archive.md) with accuracy σ (the recorded block representatives are unnecessary). Thus each source class C, pin class C′ has profiles p(j),q(j) within O_d(σN) of the corresponding raw values up to N, and all its normalized occupied cube masses are 2^{-p(j)+O_d(σN)} or 2^{-q(j)+O_d(σN)}. Class counts are exp(O_σ((1+log N)²)), and the omitted mass ≤2^{-σN+o(N)}. Use p,q in the formulas above, with L defined from p. The error in any admissible score is O_d((1+J)^2σN). Keep just the class pairs with
 p(N)+P_N≥(d+4γ)N.                                                       (2)
For each such pair fix a maximizing chain and its internal subpartitions. Call the union of the kept rectangles C_N.

Let [a,b] be one step, let Q be an occupied pin a-cell, and let P be an occupied b-subcell. We build a pin angular cutoff constant on P. First the angular law at a pin from the *original* source restricted to C∩G_N on that fibre obeys on radii comparable to 2^{-l}
 ξ_y(B(w,c 2^{-l})) ≲_c 2^{-L(l)+O_d(σN)}                              (3)
for 0≤l≤N. Besides the original cap bound, each such cap restricts sources to a tube about a bounded-length geodesic. For each j≤l the tube is covered by O_c(2^j) depth-j cells by smooth dependence on initial conditions. Each has class mass ≤2^{-p(j)+O_d(σN)}, and returning to its original mass only improves the bound. This proves (3).

Put h_b=2^{-b}R^{10σ}. At the centre z_P of P test the mass, under the full normalized pin class ρ, of
 {y′∈Q: |B_w(z_P)−B_w(y′)|≤20h_b},                                    (4)
where B_w=∂_wφ denotes eikonal coordinates. Its mean under ξ_y for y∈P is at most
 ρ(Q) 2^{−min_{a≤j≤b}[q(j)−q(a)+L(b−j)]+O_d(σN)+o(N)}.
Indeed the two-cap condition of geodesic.md §1 at separation ∼2^{-j} costs (3) with l=b−j, enlarged O(R^{10σ}) times in radius, costing only R^{O_d(σ)} by a cap covering. Use the class upper mass at depth j and the lower at a. The j=b bound covers all shorter separations. Independently (4) has mass ≤ρ(Q)2^{−q(b)+q(a)+(b−a)+O_d(σN)}, since the bi-Lipschitz coordinates (φ,B) put the admissible centres in a box of transverse size O(h_b) and longitudinal size O(2^{-a}). Thus the bound
 ρ(Q) 2^{-G(a,b)+C_dσN}
fails for a ξ_y mass ≤R^{-σ}, taking a sufficiently large C_d. This uses G before optional partitioning. The same tests are used on all specified subintervals [a′,b′] with their own parents and anchors inside this step. A smooth angular factor on each P equal to one on all the good directions at once and supported where all the tests hold with 4h_{b′} in place of 20h_{b′} has derivatives of order j bounded by C_j2^{jl_i}. Indeed an angular change O(2^{-l_i}) perturbs each difference by O(2^{-b′}) and anchors are fixed within P. Smooth the intersection with a buffer as in geodesic.md §2. Normalized derivatives retain all supports.

For r at any frequency with 2^{(1−δ)N−1}≤r≤2^{N+1}, consider the extension
 E_r f(y)=∫ exp(−irφ(y,w)) b(y,w) f(w) dw
with the product of the ordered pin factors just defined, allowing a bounded total number of normalized derivatives. For bounded pin multipliers we claim
 ||E_r||²_{L²(dw)→L²(ρ)} ≲ 2^{-P_N+O_d((1+J)^2σN)}.                     (5)
The proof is the one-angular graph argument on the dual. Expand the square of the integral on Q into children P, P′, after inserting a smooth angular partition of width c2^{-l_i}. Keep only eligible cells (nonzero amplitude somewhere in the cap) satisfying
 |B_{w_0}(z_P)−B_{w_0}(z_{P′})|≤2h_b
at the cap centre. Terms deleted are negligible by angular integration by parts: the phase gradient has size ≳rh_b, higher derivatives are O_j(r2^{-a}), and derivative costs of all later masks are ≤C_j2^{jl_i} by the length ordering. The factor per integration is O((1+2^{l_i}+2^{-a}/h_b)/(r h_b))=O(R^{-ε/2}) for small δ, by (1).

The total ρ-mass of neighbours of a fixed eligible P is bounded by ρ(Q)2^{-G(a,b)+O_d(JσN)} with the optional partitioned G. For one interval this follows by using the witness angle at P, since the whole of every P′ is in the smaller test tube. For a partition into subintervals, count the ancestors of the neighbouring cells as a tree. Within each occupied subparent of depth a′, choose a single eligible candidate descendant and its witness. Every other candidate b′-cell in that subparent is in its test tube: subtract their two final B-constraints and change angle to the witness, using 2^{-a′}2^{-l_i}≤2^{-b′}. Replacing b-cell centres by b′-centres and entire b′-cells costs O(2^{-b′}). The b′-mass within this subparent is therefore at most 2^{-G(a′,b′)+O_d(σN)} times its mass. Successive summation proves the claim for the whole step. The same holds in columns. Applying weighted Schur on each cap as in [pinned.md (9)](../geo_radial/pinned.md) now proves (5) inductively: for child integrals U_P, use
 2|U_P U_{P′}|≤ρ(P′)|U_P|²/ρ(P)+ρ(P)|U_{P′}|²/ρ(P′).
Remove the bounded current mask after this operation, sum the caps to one, then apply the child bound ρ(P)||h||²_{L²(ρ|P)} times the product of the subsequent gains to the dual input h. At the final depth use Cauchy–Schwarz. Polynomial counts and arbitrary-power errors are harmless.

For the newest normalized source class α, with arbitrary measurable |a(x)|≤1, put F(r,w)=∫exp(irφ(x,w))a(x)dα(x). At 2^{v−1}≤r≤2^{v+1}, (1−δ)N≤v≤N, the band version of [pinned.md (11)](../geo_radial/pinned.md) gives
 ∫∫|F(r,w)|² dw dr ≲ 2^{v−p(v)+O_d(σN)} ≤ 2^{v−p(N)+O_d((σ+δ)N)}.
For clarity the kernel after a smooth radial majorant is O_M(2^v(1+2^v|x−x′|)^{-M}) by the eikonal coordinate estimate, so the occupied cube upper mass at v suffices. The inverse angular expansion of geodesic.md §3 and pinned.md (10) applies since 2l_0≤N−εN. Equations (2) and (5) now give
 ∫∫_{2^{v−1}≤|r|≤2^{v+1}} |∫exp(irD(x,y)) b(y,w(x,y))a(x) dα(x)|² dr dρ(y)
   ≤ 2^{dN−p(N)−P_N+O_d((1+J)^2σN+δN)+o(N)} ≤ 2^{-3γN}.                   (6)
Bounded pin factors are permitted. On our separated supports the factor D^{(d−1)/2} to remove the geometric weight is smooth and has the separated expansion from §3 there.

## Eventual rather than uniform compatibility

Take N_m=⌈(1+δ/2)N_{m−1}⌉ with large starting depth. For a fixed m_0 and m≥m_0 define
 Γ^{[m]}=Γ∩⋂_{m_0≤i≤m} C_{N_i}.
Only the *spatial class-pair restrictions* are accumulated. Use current directional masks b from the compatible pairs in C_{N_m} just for the current block. Write Λ_m(y) for the pinned measure of Γ^{[m]}, and \widetilde Λ_m(y) for the approximation replacing Γ by Γ_{N_m} and inserting these masks. The integrated TV error is O(2^{-cN_m}) for some c>0. Indeed the loss of G_{N_m} is quantitative, and the total bad-direction mass on it is bounded by the single-step estimates summed over R^{o(1)} choices, in the original measures. Earlier restrictions can only decrease the total deletion.

The spatial intersection of the C_{N_i} can be expanded into exp(O((1+log N_m)^3))=R^{o(1)} rectangles from the class histories. Use their indicators as separate multipliers, and the rectangular representation of Γ_{N_m} at a cost ≤R^{2ξ} in norm. Thus (6) gives exponentially small squared Fourier L² norm in pin and radial frequency for \widetilde Λ_m on every shell with N_{m−1}<v≤N_m, taking ξ≪γ. The class probabilities are used only with their original weights.

Use the telescoping low-pass argument of [archive.md §4](archive.md), now in L¹(dν(y)dt) on bounded t intervals. In the term (K_{N_m}−K_{N_{m−1}})*Λ_m insert the approximant. Its error is summable in L¹ by the integrated TV estimate, the approximant contributes summably by Plancherel and the block estimate, and the terms K_{N_{m−1}}*(Λ_m−Λ_{m−1}) are absolutely summable in L¹ by monotonicity. The distributional limit is therefore absolutely continuous jointly in pin and distance relative to ν⊗dt. Uniqueness of disintegration gives the pinned conclusion. Almost every pair satisfying the strict margin belongs to one of the limiting restrictions for sufficiently large m_0, since class discards are summable and (1) of archive.md makes its class test true eventually. A countable union over m_0 and margins finishes the proof.

## Complementary oscillations, including long gaps and full packing dimension

Fix S=d/2 and any S<α<d. Take a very rapidly growing integer sequence n_i, with n_{i+1}/n_i→∞. Construct two dyadic digit sets A,B in separated subcubes of the chart. At each free level every coordinate digit is free; at a fixed level take one prescribed digit vector. For odd i freeze A on the levels
 floor(α n_i/d)<j≤n_i,
and for even i do the same for B. All other levels are free. Use independent uniform free digits for the two measures. At a typical point the depth-j raw log mass is d times the number of free levels through j, up to fixed prefix errors. Both sets have Hausdorff dimension α: the stop scales give the upper covers, and at every depth the mass exponent is at least α−o(1), hence any smaller ball exponent holds. Both have packing dimension d, since their upper local dimensions are d almost everywhere. The latter also follows directly: every positive-measure subset needs 2^{(d−o(1))j} cells along the fully branching subsequences, so no countable cover by pieces of upper box dimension bounded below d is possible. In fact every nonempty relatively open part has the same full packing dimension and infinitely many intervals of no branching of length (1−α/d+o(1))n_i.

For either orientation let x belong to the source and y to the pin set. Choose s=t slightly below α but above S, and u slightly below S with s+u>d. Fix a finite increasing chain of normalized endpoints 1−(2/3)^i, i=0,…,J, so large that the last endpoint a_J/N after integer rounding exceeds (d−s)/u by a fixed positive amount. Such a chain satisfies (1) with a fixed sufficiently small ε>0. The first step alone gives G≥uN/3−o(N) by q(j)≥t j−O(1). Hence the criterion has a fixed margin whenever p(N)≥(d−u/6)N. Otherwise there must be a source freeze interval [floor(α n_i/d)+1,n_i] with (α/d)n_i−1≤N≤C_{d,u}n_i: take the latest one that has started, using the supergeometric spacing to bound the sum of all losses through it by 2dn_i. All pin freezes that have started by this N lie before n_{i−1}=o(N). Thus q(j)=dj+o(N) uniformly for j≤N, and each step gives at least u times its length minus o(N). The final chain gain plus p(N) again exceeds dN by a fixed linear margin. Consequently the cross-pinned distance laws in both directions are absolutely continuous almost everywhere.

One can even obtain positivity of length at **every** pin in suitable compact sets with these dimensions. Remove the exceptional null sets of pins separately, and take compact positive-measure subsets A′,B′ of the remainders. The full-measure pin assertions were made for the whole original opposite law. Restriction to any positive-measure subset of that source therefore still gives positive length, simultaneously at every retained pin. The union A′∪B′ has Hausdorff dimension α, packing dimension d, and positive pinned distance length at every point. The restrictions need not preserve each original branching count, but their upper covers at the original freeze levels and their full-measure-subset dimension lower bounds persist.

More generally, no alignment of the oscillations at exact dyadic depths is needed. The argument used only that when the source has a fixed lack of entropy relative to dN, the pin has sufficiently small accumulated backward drops of q(j)−uj on a finite admissible chain. Additional errors sufficiently small in units of N are absorbed by the strict margin.
