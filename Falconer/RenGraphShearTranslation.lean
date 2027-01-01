import Falconer.RenGraphShearComparison

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Transverse part of the exact anisotropic graph coordinate map
equals the affine physical shear, with the expected Δ^{-1} scale.
This is an equality at every original point, not rounded data. -/
theorem renGraph_anisotropic_transverse_eq
    (b : OrthonormalBasis (Fin d) ℝ E) (Δ : ℝ) (hΔ : 0<Δ)
    (U : RenGraphNetTube d) (x : Fin d→ℝ) :
    renGraphLift b (fun i=>if i=U.chart then 0 else U.anisotropicPoint Δ x i)=
      Δ⁻¹ • (renGraphShear b Δ U (renGraphLift b x)-U.physicalAnchor b Δ) := by
  apply b.repr.injective
  ext i
  rw [renGraphLift_coord,map_smul,map_sub]
  change (if i=U.chart then 0 else U.anisotropicPoint Δ x i)=
    Δ⁻¹*(b.repr (renGraphShear b Δ U (renGraphLift b x)) i-b.repr (U.physicalAnchor b Δ) i)
  unfold renGraphShear RenGraphNetTube.physicalAnchor
  rw [map_sub,map_smul]
  change (if i=U.chart then 0 else U.anisotropicPoint Δ x i)=
    Δ⁻¹*((b.repr (renGraphLift b x) i-(b.repr (renGraphLift b x) U.chart)*b.repr (renGraphLift b (U.sl Δ)) i)-
      b.repr (renGraphLift b (U.it Δ)) i)
  simp only [renGraphLift_coord]
  by_cases hi : i=U.chart
  · subst i
    simp [RenGraphNetTube.sl,RenGraphNetTube.it]
  · simp [hi,RenGraphNetTube.anisotropicPoint,div_eq_mul_inv]
    ring

/-- On each original fine cell fiber, normalized shear transverse
coordinates differ from the shear of its normalized local zoom
coordinates only by one affine translation. This connects exactly
the previously selected good projection law to product coordinates. -/
theorem renGraph_anisotropic_zoom_translation
    (b : OrthonormalBasis (Fin d) ℝ E) (N n : ℕ) (hn : n≤N)
    (o : Fin d→ℝ) (U : RenGraphNetTube d) (Q p : Fin d→ℤ) :
    let δ := renDepthRadius N
    let Δ := renDepthRadius n
    let η := renDepthRadius (N-n)
    let a := renSampleCellCorner b o Δ Q
    let z := renSampleCellCorner b 0 η (RenGraphNetTube.zoomPoint N n Q p)
    let c := Δ⁻¹ • (renGraphShear b Δ U a-U.physicalAnchor b Δ)
    renGraphLift b (fun i=>if i=U.chart then 0 else U.anisotropicPoint Δ (RenGraphNetTube.gridPoint o δ p) i)=
      renGraphShear b Δ U z+c := by
  dsimp only
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let η := renDepthRadius (N-n)
  let a := renSampleCellCorner b o Δ Q
  let x := renSampleCellCorner b o δ p
  let z := renSampleCellCorner b 0 η (RenGraphNetTube.zoomPoint N n Q p)
  have hΔ := renDepthRadius_pos n
  have hz : z=Δ⁻¹ • (x-a) := by
    apply b.repr.injective
    ext i
    change b.repr (renGraphLift b (RenGraphNetTube.gridPoint 0 η (RenGraphNetTube.zoomPoint N n Q p))) i=
      b.repr (Δ⁻¹ • (renGraphLift b (RenGraphNetTube.gridPoint o δ p)-renGraphLift b (RenGraphNetTube.gridPoint o Δ Q))) i
    rw [renGraphLift_coord,map_smul,map_sub]
    change RenGraphNetTube.gridPoint 0 η (RenGraphNetTube.zoomPoint N n Q p) i=
      Δ⁻¹*(b.repr (renGraphLift b (RenGraphNetTube.gridPoint o δ p)) i-
        b.repr (renGraphLift b (RenGraphNetTube.gridPoint o Δ Q)) i)
    rw [renGraphLift_coord,renGraphLift_coord,RenGraphNetTube.zoomPoint_grid_identity N n hn o Q p i]
    ring
  have hsmul (a₀ : ℝ) (y : E) : renGraphShear b Δ U (a₀ • y)=a₀ • renGraphShear b Δ U y := by
    unfold renGraphShear
    rw [map_smul]
    change a₀ • y-(a₀*b.repr y U.chart) • renGraphLift b (U.sl Δ)=a₀ • (y-(b.repr y U.chart) • renGraphLift b (U.sl Δ))
    rw [smul_sub,smul_smul]
  rw [renGraph_anisotropic_transverse_eq b Δ hΔ U (RenGraphNetTube.gridPoint o δ p)]
  change Δ⁻¹ • (renGraphShear b Δ U x-U.physicalAnchor b Δ)=
    renGraphShear b Δ U z+Δ⁻¹ • (renGraphShear b Δ U a-U.physicalAnchor b Δ)
  rw [hz,hsmul,renGraphShear_sub,←smul_add]
  congr 1
  abel

end
end Falconer
