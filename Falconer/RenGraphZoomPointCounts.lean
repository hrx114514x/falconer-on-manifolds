import Falconer.RenGraphZoomGeometry
import Falconer.RenGraphDualNice

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact affine transport of the original half-open cell and cube
intersection under the dyadic zoom, including cell boundaries. -/
theorem renGraph_zoom_cube_iff
    (b : OrthonormalBasis (Fin d) ℝ E) (N n : ℕ) (hn : n≤N)
    (o : Fin d → ℝ) (Q p : Fin d → ℤ) (c : Fin d → ℝ) (r : ℝ) :
    let δ := renDepthRadius N
    let Δ := renDepthRadius n
    let δ' := renDepthRadius (N-n)
    let a := RenGraphNetTube.gridPoint o Δ Q
    (renPhysicalCell b 0 δ' (RenGraphNetTube.zoomPoint N n Q p)∩
      {x | ∀ i,c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty ↔
    (renPhysicalCell b o δ p ∩
      {x | ∀ i,a i+Δ*c i≤b.repr x i ∧ b.repr x i<(a i+Δ*c i)+Δ*r}).Nonempty := by
  dsimp only
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let δ' := renDepthRadius (N-n)
  let a := RenGraphNetTube.gridPoint o Δ Q
  let a' := renGraphLift b a
  have hδ := renDepthRadius_pos N
  have hΔ := renDepthRadius_pos n
  have hδ' := renDepthRadius_pos (N-n)
  have hratio : δ/Δ=δ' := RenGraphNetTube.renDepthRadius_ratio N n hn
  have hδe : Δ*δ'=δ := by rw [←hratio]; field_simp [hΔ.ne']
  have he (i : Fin d) : a i+Δ*RenGraphNetTube.gridPoint 0 δ' (RenGraphNetTube.zoomPoint N n Q p) i=
      RenGraphNetTube.gridPoint o δ p i := by
    rw [RenGraphNetTube.zoomPoint_grid_identity N n hn o Q p i]
    change a i+Δ*((RenGraphNetTube.gridPoint o δ p i-a i)/Δ)=_
    field_simp
    <;> ring
  constructor
  · rintro ⟨y,hy,hc⟩
    let x := a'+Δ • y
    have hxcoord (i : Fin d) : b.repr x i=a i+Δ*b.repr y i := by
      simp only [x,a',map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,renGraphLift_coord]
    have hy' := (renPhysicalCell_iff b 0 hδ' _ y).mp hy
    refine ⟨x,(renPhysicalCell_iff b o hδ p x).mpr ?_,?_⟩
    · intro i
      obtain ⟨hyl,hyu⟩ := hy' i
      rw [hxcoord,←he]
      constructor
      · exact add_le_add_left (mul_le_mul_of_nonneg_left hyl hΔ.le) _
      · have hh := mul_lt_mul_of_pos_left hyu hΔ
        rw [mul_add,hδe] at hh
        linarith
    · intro i
      obtain ⟨hyl,hyu⟩ := hc i
      rw [hxcoord]
      exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left hyl hΔ.le) _,
        by linarith [mul_lt_mul_of_pos_left hyu hΔ]⟩
  · rintro ⟨x,hx,hc⟩
    let y := Δ⁻¹ • (x-a')
    have hycoord (i : Fin d) : b.repr y i=(b.repr x i-a i)/Δ := by
      simp only [y,a',map_smul,map_sub,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,renGraphLift_coord]
      ring
    have hx' := (renPhysicalCell_iff b o hδ p x).mp hx
    refine ⟨y,(renPhysicalCell_iff b 0 hδ' _ y).mpr ?_,?_⟩
    · intro i
      obtain ⟨hxl,hxu⟩ := hx' i
      rw [hycoord]
      constructor
      · apply (le_div_iff₀ hΔ).mpr
        rw [←he i] at hxl
        linarith
      · apply (div_lt_iff₀ hΔ).mpr
        rw [←he i] at hxu
        nlinarith [hδe]
    · intro i
      obtain ⟨hcl,hcu⟩ := hc i
      rw [hycoord]
      constructor
      · apply (le_div_iff₀ hΔ).mpr
        linarith
      · apply (div_lt_iff₀ hΔ).mpr
        nlinarith

/-- Counts for the exact zoom occupied addresses coincide with
original actual cube counts, without any rounding enlargement. -/
theorem renGraph_zoom_cube_count
    (b : OrthonormalBasis (Fin d) ℝ E) (N n : ℕ) (hn : n≤N)
    (o : Fin d → ℝ) (Q : Fin d → ℤ) (P : Finset (Fin d → ℤ))
    (c : Fin d → ℝ) (r : ℝ) :
    let δ := renDepthRadius N
    let Δ := renDepthRadius n
    let δ' := renDepthRadius (N-n)
    let a := RenGraphNetTube.gridPoint o Δ Q
    renGraphPointCubeCount b 0 δ' (P.image (RenGraphNetTube.zoomPoint N n Q)) c r =
      renGraphPointCubeCount b o δ P (fun i=>a i+Δ*c i) (Δ*r) := by
  dsimp only
  unfold renGraphPointCubeCount
  have he : (P.image (RenGraphNetTube.zoomPoint N n Q)).filter (fun z =>
        (renPhysicalCell b 0 (renDepthRadius (N-n)) z ∩
          {x | ∀ i,c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty)=
      (P.filter (fun p =>
        (renPhysicalCell b o (renDepthRadius N) p ∩
          {x | ∀ i,RenGraphNetTube.gridPoint o (renDepthRadius n) Q i+renDepthRadius n*c i≤b.repr x i ∧
            b.repr x i<(RenGraphNetTube.gridPoint o (renDepthRadius n) Q i+renDepthRadius n*c i)+renDepthRadius n*r}).Nonempty)).image
        (RenGraphNetTube.zoomPoint N n Q) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hcube⟩ := Finset.mem_filter.mp hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(renGraph_zoom_cube_iff b N n hn o Q p c r).mp hcube⟩,rfl⟩
    · intro hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hp,hcube⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,(renGraph_zoom_cube_iff b N n hn o Q p c r).mpr hcube⟩
  rw [he,Finset.card_image_of_injective _ (RenGraphNetTube.zoomPoint_injective N n Q)]

end
end Falconer
