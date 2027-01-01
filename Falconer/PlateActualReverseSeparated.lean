import Falconer.PlateReverseRay

/-! Uniform true reverse-ray geometry on separate compact forward and
reverse collars (a single convex collar containing both orientations
would contain a diagonal pair). -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The reverse residual using the true compact collars and true
radial derivative. The reverse separations are expressed in the
coordinate norm, not in an independent frame. -/
theorem plateActualReverseRow_separated
    (Exp Log : E × E → E) (S T K K' : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hK : IsCompact K) (hKT : K ⊆ T)
    (hK' : IsCompact K') (hconv' : Convex ℝ K') (hKT' : K' ⊆ T)
    (δ B : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hγ : ∀ p ∈ K, fderiv ℝ (fun q => Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p)
    (hsep : ∀ p ∈ K', δ ≤ ‖Log p‖) :
    ∃ L > (0:ℝ), ∀ x y x' y' : E, (x,y) ∈ K → (y,x) ∈ K' → (y',x') ∈ K' →
      ∀ H : Submodule ℝ E, ∀ r : ℝ,
      dist (y',x') (y,x) ≤ r → ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ B*r →
      let v := ‖Log (y',x')‖⁻¹ • Log (y',x')
      ‖v - ((LinearMap.ker
        (Hᗮ.orthogonalProjection.comp (fderiv ℝ (fun q => Log (x,q)) y)).toLinearMap).orthogonalProjection v : E)‖ ≤ L*r := by
  obtain ⟨M,hM,hMb⟩ := plate_shared_exp_derivative_bound Exp Log S T K hS hExp hLog.continuousOn
    hK hKT (fun p hp => (hright p hp).1)
  obtain ⟨A,hA,hAb⟩ := plate_reverse_direction_joint_bound Log T K' hT hLog hK' hconv' hKT' hδ
  refine ⟨A+M*B/δ,by positivity,fun x y x' y' hxy hyx hyx' H r hd hb => ?_⟩
  have hshift := (hAb (y',x') hyx' (y,x) hyx (hsep _ hyx') (hsep _ hyx)).trans
    (mul_le_mul_of_nonneg_left hd hA.le)
  exact plate_shared_reverse_ray_residual Exp Log S T hS hT hExp hLog hright hleft
    x y (hKT hxy) H (hγ (x,y) hxy) _ hδ (hsep _ hyx) hb hshift (hMb (x,y) hxy)

/-- The true paired ray and metric unit identity imply the requisite
separation on the reverse collar, without choosing new velocities. -/
theorem plateActualReverseSeparation_of_metric
    (G : E → E →L[ℝ] E) (Log : E × E → E)
    (Ray : ℝ × (E × E) → E × E)
    (K K' : Set (E × E))
    {ρ₀ B : ℝ} (hρ₀ : 0 < ρ₀) (hB : 0 < B)
    (hswap : ∀ p ∈ K', (p.2,p.1) ∈ K)
    (hrev : ∀ p ∈ K, Log (p.2,p.1) = -(Ray (1,(p.1,Log p))).2)
    (hr : ∀ p ∈ K, ρ₀ ≤ coordinateMetricSpeed G p.1 (Log p))
    (hunit : ∀ p ∈ K,
      ⟪G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • (Ray (1,(p.1,Log p))).2),
        ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • (Ray (1,(p.1,Log p))).2)⟫_ℝ = 1)
    (hcmp : ∀ p ∈ K, coordinateMetricSpeed G p.2 (Ray (1,(p.1,Log p))).2 ≤
      B*‖(Ray (1,(p.1,Log p))).2‖) :
    ∀ p ∈ K', ρ₀/B ≤ ‖Log p‖ := by
  intro p hp
  let q := (p.2,p.1)
  have hq : q ∈ K := hswap p hp
  have hlo := plate_reverse_coordinate_radius_lower G q.2 _ hρ₀ hB
    (hr q hq) (hunit q hq) (hcmp q hq)
  have he := hrev q hq
  have he' : Log p = -(Ray (1,(q.1,Log q))).2 := by simpa [q] using he
  rwa [he',norm_neg]

end
end FrostmanCube
end Falconer
