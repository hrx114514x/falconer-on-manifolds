import Falconer.ActualSuffixProjectionFamily

open Set Metric Filter
open scoped ContDiff Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- Exact oddness of the actual phase gives odd anchor covectors,
including every original actual descendant centre. -/
theorem suffixProjectionCovector_odd_actual
    (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (U : Set E)
    (hU : IsOpen U) (hroot : suffixPhysicalCube b o C⊆U)
    (hodd : ∀ w:E, ‖w‖=1 → ∀ z∈U, Φ (-w,z) = -Φ (w,z)) :
    ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ b o C j (-w) =
      -suffixProjectionCovector Φ b o C j w := by
  intro j w
  let z := suffixPhysicalCentre b o (C.descend j.2)
  have hz : z∈U := hroot (C.descend_subset j.2 (suffixPhysicalCentre_mem b o _))
  have he : (fun x => Φ (-(w:E),x)) =ᶠ[𝓝 z] (fun x => -Φ ((w:E),x)) := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact hodd _ (mem_sphere_zero_iff_norm.mp w.property) x hx
  change fderiv ℝ (fun x => Φ (-(w:E),x)) z = -fderiv ℝ (fun x => Φ ((w:E),x)) z
  rw [he.fderiv_eq,fderiv_neg]

/-- The actual projection-family buffer follows from the same smooth
phase's compact covector drift and the actual half-open anchor diameter.
Invalid anchor/descriptor pairs have empty domains. -/
theorem suffixProjectionCovector_gap_actual
    (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (O U Z : Set E) (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U)
    (hroot : suffixPhysicalCube b o C⊆Z)
    (hunit : ∀ w:E, ‖w‖=1 → w∈O) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU)) :
    ∃ K≥0, ∀ {R σ J c : ℝ}, 0<R → 0<J → 0<c → 4*c*K*J≤R^(450*σ) →
      ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
        ∀ xy∈suffixProjectionDomain b o C j,
        ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
          suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j := by
  let F := fun p : E×E => fderiv ℝ (fun z => Φ (p.1,z)) p.2
  have hF : ContDiffOn ℝ ∞ F (O×ˢU) := smoothPatch_partial_right_smooth Φ (hO.prod hU) hΦ
  let S := sphere (0:E) 1
  have hSO : S⊆O := fun w hw => hunit w (by simpa [S,mem_sphere,dist_zero_right] using hw)
  obtain ⟨K,hK,HK⟩ := smoothPatch_compact_open_lipschitz (S×ˢZ) (O×ˢU)
    ((isCompact_sphere (0:E) 1).prod hZ) (hO.prod hU) (Set.prod_mono hSO hZU) F (hF.of_le (by simp))
  let K' := K*Real.sqrt d*C.side
  have hK' : 0≤K' := by dsimp [K']; have h := C.pos; positivity
  refine ⟨K',hK',?_⟩
  intro R σ J c hR hJ hc hlarge n j w v hw
  apply fullAnchor_width_gap_actual (suffixProjectionDomain b o C j)
    (fun u (xy : E×E) => suffixProjectionCovector Φ b o C j u (xy.1-xy.2))
    hR hc hJ hK' hlarge j.1.1 j.1.2.1 n _ w v hw
  intro u v xy hxy
  have hanchor : j.2.length=j.1.1 := by
    by_contra! hn
    simp [suffixProjectionDomain,hn] at hxy
  have hxy' : xy∈suffixPhysicalCube b o (C.descend j.2)×ˢsuffixPhysicalCube b o (C.descend j.2) := by
    simpa [suffixProjectionDomain,hanchor] using hxy
  let z := suffixPhysicalCentre b o (C.descend j.2)
  have hz : z∈Z := hroot (C.descend_subset j.2 (suffixPhysicalCentre_mem b o _))
  have HD := HK ((u:E),z) ⟨u.property,hz⟩
    ((v:E),z) ⟨v.property,hz⟩
  have hD : ‖suffixProjectionCovector Φ b o C j u-suffixProjectionCovector Φ b o C j v‖≤K*dist v u := by
    rw [dist_comm v u]
    change ‖suffixProjectionCovector Φ b o C j u-suffixProjectionCovector Φ b o C j v‖≤K*dist (u:E) (v:E)
    simpa [suffixProjectionCovector,F,z,Prod.dist_eq,dist_eq_norm] using HD
  have hdiam := suffixPhysicalCube_diam b o (C.descend j.2) hxy'.1 hxy'.2
  rw [dist_eq_norm,C.descend_side,hanchor,div_eq_mul_inv,← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at hdiam
  calc
    _ = ‖(suffixProjectionCovector Φ b o C j u-suffixProjectionCovector Φ b o C j v) (xy.1-xy.2)‖ := by
      rw [ContinuousLinearMap.sub_apply]
    _ ≤ ‖suffixProjectionCovector Φ b o C j u-suffixProjectionCovector Φ b o C j v‖*‖xy.1-xy.2‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K*dist v u)*(Real.sqrt d*(C.side*(2:ℝ)^(-(j.1.1:ℝ)))) :=
      mul_le_mul hD hdiam (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [K']; ring

end
end Falconer
