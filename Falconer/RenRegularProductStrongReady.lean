import Falconer.RenGraphRegularActualProduct
import Falconer.RenGraphProductStrongReduction
import Falconer.RenGraphProductDegreeThin
import Falconer.RenGraphProductPointBounds

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The completely actual normalized regular graph product output
contradicts the single-family strong affine slicing statement with
the indicated explicit numerical slack. No product lower bound is
assumed. Original tube labels are only thinned or removed when
inactive, never replaced or multiplied. -/
theorem ren_regular_product_ready_from_strong_slice
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k≤d)
    (o : Fin d→ℝ) (q t : ℝ) (cost : RenRegularProductCosts)
    (hB : 0≤cost.B) (hC : 0≤cost.C) (hK : 1≤cost.Kx) (hκ : 0≤cost.κ)
    (hax : 0<cost.ax)
    (hReady : renRegularProductReady b n k o q t cost)
    (D : ℕ) (hD : 0<D) (ρ M α Lmax β : ℝ) (hρ : 0≤ρ) (hρ1 : ρ≤1) (hα : 0≤α)
    (hAlpha : α≤ρ^2/2) (hBeta : β<ρ^2/2)
    (hStrong : renGraphStrongAffineSliceAt b (renDepthRadius n) k (t-q) cost.κ cost.B
      (4*cost.B+cost.C) (renDepthRadius n) cost.Ky
      (((2*⌈2*cost.C⌉₊+1:ℕ):ℝ)^(d-1)*cost.Kx*(renProductPlateConstant d (2*cost.B) cost.C)^cost.κ) M α Lmax β) :
    let δ := renDepthRadius n
    (D:ℝ)*δ^q≤cost.aD →
    M*((2*⌈2*cost.C⌉₊+1:ℕ):ℝ)^(d-1)≤D*(cost.ax/δ^q) →
    ρ*(cost.bT/δ^(2*q))*((2*⌈2*cost.C⌉₊+1:ℕ):ℝ)^(d-1)≤D*(cost.ax/δ^q) →
    ((2*⌈cost.C+1⌉₊+1:ℕ):ℝ)^(d-1)*((2*⌈2*cost.C⌉₊+1:ℕ):ℝ)^(d-1)*(cost.bT/δ^(2*q))≤D*Lmax →
    False := by
  dsimp only
  let δ := renDepthRadius n
  have hδ : 0<δ := renDepthRadius_pos n
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hq0 : 0<δ^q := Real.rpow_pos_of_pos hδ _
  have h2q0 : 0<δ^(2*q) := Real.rpow_pos_of_pos hδ _
  intro hDnum hMin hDensity hImage
  obtain ⟨U,Y,X,T,G,hY,hYbound,hYprof,hX,hTupper,hTgeom,hG⟩ := hReady
  let Z := Y.biUnion fun y=>(X y).image (U.productPoint y)
  have hZ (y : ℤ) (hy : y∈Y) (z : Fin d→ℤ) (hz : z∈X y) : U.productPoint y z∈Z :=
    Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image_of_mem _ hz⟩
  have hGdegree (p : Fin d→ℤ) (hp : p∈Z) : D≤(G p).card := by
    exact_mod_cast (le_of_mul_le_mul_right (hDnum.trans (hG p hp).2.1) hq0)
  obtain ⟨F,hFsub,hFdegree⟩ := renGraph_product_degree_thin Z G D hGdegree
  let T' := Z.biUnion F
  have hTsub : T'⊆T := by
    intro a ha
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    exact (hG p hp).1 (hFsub p ha)
  have hT'upper : (T'.card:ℝ)≤cost.bT/δ^(2*q) := by
    apply (le_div_iff₀ h2q0).mpr
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hTsub) h2q0.le).trans hTupper
  have hXmin (y : ℤ) (hy : y∈Y) : cost.ax/δ^q≤((X y).card:ℝ) :=
    (div_le_iff₀ hq0).mpr (hX y hy).1
  have hXbound (y : ℤ) (hy : y∈Y) (z : Fin d→ℤ) (hz : z∈X y) :
      ‖renSampleCellCorner b (U.productOrigin o) δ (U.productPoint y z)‖≤2*cost.B :=
    (renGraph_productPoint_norm b U o δ y z ((hX y hy).2.1 z hz).1 cost.B cost.B
      (hYbound y hy) ((hX y hy).2.1 z hz).2).trans_eq (by ring)
  have hT'nonempty : T'.Nonempty := by
    obtain ⟨y,hy⟩ := hY
    have hpos : 0<((X y).card:ℝ) := (div_pos hax hq0).trans_le (hXmin y hy)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
    have hp := hZ y hy z hz
    have hFpos : 0<(F (U.productPoint y z)).card := by simpa [hFdegree _ hp] using hD
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hFpos
    exact ⟨a,Finset.mem_biUnion.mpr ⟨_,hp,ha⟩⟩
  have hT'geom (a : RenGraphNetTube d) (ha : a∈T') :
      a.canonical ∧ a.chart=U.chart ∧ (∀ i,|a.sl δ i|≤1) ∧ ∀ i,|a.it δ i|≤4*cost.B+cost.C := by
    have hg := hTgeom a (hTsub ha)
    refine ⟨hg.1,hg.2.1,hg.2.2,?_⟩
    obtain ⟨p,hp,haF⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨y,hy,hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hp'
    have hbound : ‖renSampleCellCorner b (U.productOrigin o) δ p‖≤2*cost.B := by rw [←he]; exact hXbound y hy z hz
    intro i
    exact (renGraph_hit_intercept_bound b (U.productOrigin o) δ cost.C (2*cost.B) p a hbound hg.2.2
      ((hG p hp).2.2 a (hFsub p haF)) i).trans (by nlinarith [mul_le_mul_of_nonneg_left hδ1 hC])
  apply renGraph_product_contradiction_from_strong_slice b δ cost.C (2*cost.B) cost.B (4*cost.B+cost.C) δ (t-q) cost.κ cost.Kx cost.Ky
    hδ hC (by positivity) hδ.le hκ hK U o Y X T' F D k hD hk hY hT'nonempty hYbound
    (fun c r hr _=>hYprof c r hr)
    (fun y hy z hz=>((hX y hy).2.1 z hz).1) hXbound
    (fun y hy z hz=>⟨hFdegree _ (hZ y hy z hz),fun a ha=>Finset.mem_biUnion.mpr ⟨_,hZ y hy z hz,ha⟩,
      fun a ha=>(hG _ (hZ y hy z hz)).2.2 a (hFsub _ ha)⟩)
    hT'geom (fun y hy c W hW r hr _=>(hX y hy).2.2 c W hW r hr)
    (cost.ax/δ^q) ρ M α Lmax β hρ hρ1 hα hXmin hMin
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT'upper hρ) (by positivity)).trans hDensity
  · exact (mul_le_mul_of_nonneg_left hT'upper (by positivity)).trans hImage
  · exact hAlpha
  · exact hBeta
  · exact hStrong

end
end Falconer
