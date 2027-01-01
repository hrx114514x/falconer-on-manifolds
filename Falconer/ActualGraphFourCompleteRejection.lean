import Falconer.ActualGraphAngularUniform
import Falconer.ActualGraphFourRadialSupport
import Falconer.ActualGraphGlobalCaps
import Falconer.ActualGraphNullMasks

set_option maxHeartbeats 1400000
open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- The three true physical center tests yield a common bound on the
actual whole original four-transform edge. This result has no assumed
oscillatory bound; all branches are proved by the previously verified
actual radial and angular integrals. Cap weights are actual smooth
real factors, and each endpoint symbol is the original spatial mask. -/
theorem actualGraphFourTransforms_complete_rejection {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (B : OrthonormalBasis ι ℝ (RemoteAxisSpace n))
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ w : E, ‖w‖=1 → ∀ x ∈ S, (e,(w,x)) ∈ U)
    (hinv : ∀ e p w z, (e,(p,z)) ∈ U → (e,(w,z)) ∈ U →
      radialNormalize p=radialNormalize w → ψ (e,(p,z))=ψ (e,(w,z)))
    (J : ℕ) :
    ∃ M  ≥  (0:ℝ), ∃ C  ≥  (0:ℝ), ∀ e ∈ I, ∀ q₁ q₂ : DirectionSphere E,
      ∀ T₁ T₂ : RemoteAxisSpace n →ₗᵢ[ℝ] E,
      (∀ v, ⟪(q₁:E),T₁ v⟫_ℝ=0) → (∀ v, ⟪(q₂:E),T₂ v⟫_ℝ=0) →
      (∀ v:E, ⟪v,(q₁:E)⟫_ℝ=0 → ∃ a, T₁ a=v) →
      (∀ v:E, ⟪v,(q₂:E)⟫_ℝ=0 → ∃ a, T₂ a=v) →
      Module.finrank ℝ E=Module.finrank ℝ (RemoteAxisSpace n)+1 →
      ∀ x₁₀ y₁₀ x₂₀ y₂₀:S, ∀ {τ s d δ W R : ℝ},
      0 < τ → 0 ≤ s → 0 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ W → 0 < R →
      ‖e • (x₁₀:E)-e • (y₁₀:E)‖ ≤ d → ‖e • (x₂₀:E)-e • (y₂₀:E)‖ ≤ d →
      M*(4*s+d*δ+d*δ) ≤ τ/2 → M*(2*s+d*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∀ (μ₁ μ₂ ν₁ ν₂ : Measure S) [IsFiniteMeasure ((volume : Measure E).toSphere)]
        [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∀ (β₁ β₂:E→ℝ) (b₁ b₂ c₁ c₂:E→S→ℂ),
      ContDiff ℝ ∞ β₁ → ContDiff ℝ ∞ β₂ →
      Measurable (fun p:DirectionSphere E × S=>b₁ p.1 p.2) →
      Measurable (fun p:DirectionSphere E × S=>b₂ p.1 p.2) →
      Measurable (fun p:DirectionSphere E × S=>c₁ p.1 p.2) →
      Measurable (fun p:DirectionSphere E × S=>c₂ p.1 p.2) →
      (∀ q:DirectionSphere E,0 ≤ β₁ q ∧ β₁ q ≤ 1) → (∀ q:DirectionSphere E,0 ≤ β₂ q ∧ β₂ q ≤ 1) →
      (∀ q:DirectionSphere E,∀ x,‖b₁ q x‖ ≤ 1) → (∀ q:DirectionSphere E,∀ x,‖b₂ q x‖ ≤ 1) →
      (∀ q:DirectionSphere E,∀ x,‖c₁ q x‖ ≤ 1) → (∀ q:DirectionSphere E,∀ x,‖c₂ q x‖ ≤ 1) →
      (∀ x:E,δ/4 ≤ dist x (q₁:E) → β₁ x=0) → (∀ x:E,δ/4 ≤ dist x (q₂:E) → β₂ x=0) →
      (∀ᵐ x ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂),
        ‖e • (x.1.1:E)-e • (x₁₀:E)‖ ≤ s ∧ ‖e • (x.2.1:E)-e • (y₁₀:E)‖ ≤ s ∧
        ‖e • (x.1.2:E)-e • (x₂₀:E)‖ ≤ s ∧ ‖e • (x.2.2:E)-e • (y₂₀:E)‖ ≤ s ∧
        ‖e • (x.1.1:E)-e • (x.2.1:E)‖/τ ≤ W ∧ ‖e • (x.1.2:E)-e • (x.2.2:E)‖/τ ≤ W) →
      (∀ x:S, ContDiff ℝ ∞ (fun a=>b₁ a x) ∧ ContDiff ℝ ∞ (fun a=>b₂ a x) ∧
        ContDiff ℝ ∞ (fun a=>c₁ a x) ∧ ContDiff ℝ ∞ (fun a=>c₂ a x)) →
      (∀ w ∈ sphere (0:E) 1, ∀ i ≤ J, ‖iteratedFDeriv ℝ i (fun a=>(β₁ a:ℂ)) w‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (fun a=>(β₂ a:ℂ)) w‖ ≤ W^i ∧ ∀ x:S,
        ‖iteratedFDeriv ℝ i (fun a=>b₁ a x) w‖ ≤ W^i ∧ ‖iteratedFDeriv ℝ i (fun a=>b₂ a x) w‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i (fun a=>c₁ a x) w‖ ≤ W^i ∧ ‖iteratedFDeriv ℝ i (fun a=>c₂ a x) w‖ ≤ W^i) →
      (¬(0 < incidenceMass (μ:=(volume : Measure E).toSphere) (ν:=μ₁) (fun q=>β₁ q) (fun q=>b₁ q) ∧
        0 < incidenceMass (μ:=(volume : Measure E).toSphere) (ν:=μ₂) (fun q=>β₂ q) (fun q=>b₂ q) ∧
        0 < incidenceMass (μ:=(volume : Measure E).toSphere) (ν:=ν₁) (fun q=>β₁ q) (fun q=>c₁ q) ∧
        0 < incidenceMass (μ:=(volume : Measure E).toSphere) (ν:=ν₂) (fun q=>β₂ q) (fun q=>c₂ q) ∧
        |actualGraphScalarSum ψ e q₁ q₂ x₁₀ y₁₀ x₂₀ y₂₀| ≤ τ ∧
        ‖e • retainedAngular ψ (e,((q₁:E),(x₁₀:E)))-e • retainedAngular ψ (e,((q₁:E),(y₁₀:E)))‖ ≤ τ ∧
        ‖e • retainedAngular ψ (e,((q₂:E),(x₂₀:E)))-e • retainedAngular ψ (e,((q₂:E),(y₂₀:E)))‖ ≤ τ)) →
      ‖actualGraphFourTransforms ψ e R ((volume : Measure E).toSphere.prod (volume : Measure E).toSphere)
        μ₁ μ₂ ν₁ ν₂ (fun q=>((β₁ q.1*β₂ q.2:ℝ):ℂ)) (fun q=>b₁ q) (fun q=>b₂ q)
        (fun q=>c₁ q) (fun q=>c₂ q)‖ ≤
        C*(4*W/(R*τ))^J*((μ₁.real univ*μ₂.real univ)*(ν₁.real univ*ν₂.real univ)) := by
  let α := (volume : Measure E).toSphere
  let A := α.real univ
  let V := (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (1/2))
  have hA : 0 ≤ A := measureReal_nonneg
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨Mr,hMr,HR⟩ := actualGraphFourTransforms_radial_restriction_mass hU hψ hI hS hcS
    (fun e he w hw x hx => hdom e he w (by simpa [mem_sphere,dist_zero_right] using hw) x hx)
  obtain ⟨M₁,hM₁,C₁,hC₁,H₁⟩ := actualGraphFourTransforms_angular_first_center_uniform hU hψ B hI hS hcI hcS hdom hinv J
  obtain ⟨M₂,hM₂,C₂,hC₂,H₂⟩ := actualGraphFourTransforms_angular_second_center_uniform hU hψ B hI hS hcI hcS hdom hinv J
  let M := max Mr (max M₁ M₂)
  let C := A*A*graphRadialCutoffConstant J+V*C₁*A*(15/4)+V*C₂*A*(15/4)
  have hC : 0 ≤ C := by dsimp [C]; linarith [mul_nonneg (mul_nonneg hA hA) (graphRadialCutoffConstant_nonneg J),mul_nonneg (mul_nonneg (mul_nonneg hV hC₁) hA) (by norm_num : (0:ℝ) ≤ 15/4),mul_nonneg (mul_nonneg (mul_nonneg hV hC₂) hA) (by norm_num : (0:ℝ) ≤ 15/4)]
  refine ⟨M,hMr.trans (le_max_left _ _),C,hC,?_⟩
  intro e he q₁ q₂ T₁ T₂ ht₁ ht₂ htr₁ htr₂ hdim x₁₀ y₁₀ x₂₀ y₂₀ τ s d δ W R hτ hs hd hδ hδ1 hW hR
    hdiam₁ hdiam₂ hbudgetr hbudgeta μ₁ μ₂ ν₁ ν₂ iα iμ₁ iμ₂ iν₁ iν₂
    β₁ β₂ b₁ b₂ c₁ c₂ hβ₁ hβ₂ hb₁ hb₂ hc₁ hc₂ hβ₁B hβ₂B hb₁B hb₂B hc₁B hc₂B hS₁ hS₂
    hclose hsmooth hjets hnot
  let w₁ : DirectionSphere E→ℝ := fun q=>β₁ q
  let w₂ : DirectionSphere E→ℝ := fun q=>β₂ q
  let Wc (q:ActualGraphAngles E) : ℂ := ((w₁ q.1*w₂ q.2:ℝ):ℂ)
  have hq₁ : ‖(q₁:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using q₁.property
  have hq₂ : ‖(q₂:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using q₂.property
  have hwt₁ : Measurable w₁ := hβ₁.continuous.measurable.comp measurable_subtype_coe
  have hwt₂ : Measurable w₂ := hβ₂.continuous.measurable.comp measurable_subtype_coe
  have hwb (q:ActualGraphAngles E) : ‖Wc q‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hβ₁B _).1 (hβ₂B _).1)]
    exact (mul_le_mul (hβ₁B _).2 (hβ₂B _).2 (hβ₂B _).1 zero_le_one).trans_eq (one_mul _)
  have hβ₁c : ContDiff ℝ ∞ (fun a=>(β₁ a:ℂ)) := Complex.ofRealCLM.contDiff.comp hβ₁
  have hβ₂c : ContDiff ℝ ∞ (fun a=>(β₂ a:ℂ)) := Complex.ofRealCLM.contDiff.comp hβ₂
  have hβ₁cn (q:DirectionSphere E) : ‖(β₁ q:ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hβ₁B q).1] using (hβ₁B q).2
  have hβ₂cn (q:DirectionSphere E) : ‖(β₂ q:ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hβ₂B q).1] using (hβ₂B q).2
  let p := 4*W/(R*τ)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let raw := (μ₁.real univ*μ₂.real univ)*(ν₁.real univ*ν₂.real univ)
  have hraw : 0 ≤ raw := by dsimp [raw]; positivity
  by_cases ha : 0 < incidenceMass (μ:=α) (ν:=μ₁) w₁ (fun q=>b₁ q) ∧
      0 < incidenceMass (μ:=α) (ν:=μ₂) w₂ (fun q=>b₂ q) ∧
      0 < incidenceMass (μ:=α) (ν:=ν₁) w₁ (fun q=>c₁ q) ∧
      0 < incidenceMass (μ:=α) (ν:=ν₂) w₂ (fun q=>c₂ q)
  · by_cases hr : τ < |actualGraphScalarSum ψ e q₁ q₂ x₁₀ y₁₀ x₂₀ y₂₀|
    · have h := HR (α.prod α) μ₁ μ₂ ν₁ ν₂ J e he q₁ q₂ x₁₀ y₁₀ x₂₀ y₂₀ Wc
        (fun q=>b₁ q) (fun q=>b₂ q) (fun q=>c₁ q) (fun q=>c₂ q)
        (Complex.continuous_ofReal.measurable.comp ((hwt₁.comp measurable_fst).mul (hwt₂.comp measurable_snd)))
        hb₁ hb₂ hc₁ hc₂ hwb hb₁B hb₂B hc₁B hc₂B hR hτ hs hd hd hδ.le hδ.le
        hdiam₁ hdiam₂ ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hbudgetr) hr
        (by
          intro q hq
          have hq₁' : ¬ δ/4 ≤ dist (q.1:E) (q₁:E) := fun h=>hq (by simp [Wc,w₁,hS₁ _ h])
          have hq₂' : ¬ δ/4 ≤ dist (q.2:E) (q₂:E) := fun h=>hq (by simp [Wc,w₂,hS₂ _ h])
          exact ⟨(lt_of_not_ge hq₁').le.trans (by linarith), (lt_of_not_ge hq₂').le.trans (by linarith)⟩)
        (hclose.mono (fun x hx => ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩))
      rw [← univ_prod_univ,measureReal_prod_prod] at h
      change ‖actualGraphFourTransforms ψ e R (α.prod α) μ₁ μ₂ ν₁ ν₂ Wc (fun q=>b₁ q) (fun q=>b₂ q)
        (fun q=>c₁ q) (fun q=>c₂ q)‖ ≤ C*p^J*raw
      refine h.trans ?_
      have hratio : (R*(τ/2))⁻¹  ≤  p := by
        dsimp [p]; rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (show 0 ≤ R*τ by positivity) (show 0 ≤ 2*W-1 by linarith)]
      calc
        _ = (A*A*graphRadialCutoffConstant J)*((R*(τ/2))⁻¹)^J*raw := by
          dsimp [A,raw]; rw [inv_pow]; ring
        _  ≤  C*p^J*raw := by
          gcongr
          dsimp [C]; linarith [mul_nonneg (mul_nonneg (mul_nonneg hV hC₁) hA) (by norm_num : (0:ℝ) ≤ 15/4),
            mul_nonneg (mul_nonneg (mul_nonneg hV hC₂) hA) (by norm_num : (0:ℝ) ≤ 15/4)]
    · by_cases h₁ : τ < ‖e • retainedAngular ψ (e,((q₁:E),(x₁₀:E)))-e • retainedAngular ψ (e,((q₁:E),(y₁₀:E)))‖
      · have h := H₁ q₁ hq₁ T₁ ht₁ htr₁ hdim e he x₁₀ y₁₀ hτ hs hd hδ hδ1 hW hR h₁ hdiam₁
          ((mul_le_mul_of_nonneg_right ((le_max_left M₁ M₂).trans (le_max_right Mr _)) (by positivity)).trans hbudgeta)
          α μ₁ μ₂ ν₁ ν₂ (fun a=>(β₁ a:ℂ)) (fun q=>(β₂ q:ℂ)) b₁ c₁ (fun q=>b₂ q) (fun q=>c₂ q)
          hβ₁c (Complex.continuous_ofReal.measurable.comp hwt₂) hb₁ hc₁ hb₂ hc₂ hβ₁cn hβ₂cn hb₁B hc₁B hb₂B hc₂B
          (fun w hw=>actualGraph_chord_to_gnomonic_support (q₁:E) hq₁ T₁ ht₁ htr₁ hδ hδ1 β₁ hS₁ w (by change (β₁ (w:E):ℂ) ≠ 0 at hw; exact_mod_cast hw))
          (by
            filter_upwards [hclose] with x hx
            refine ⟨hx.1,hx.2.1,hx.2.2.2.2.1,(hsmooth x.1.1).1,(hsmooth x.2.1).2.2.1,?_⟩
            intro v hv j hj
            have hw : gnomonicChart (q₁:E) T₁ v ∈ sphere (0:E) 1 := by
              rw [mem_sphere,dist_zero_right]; exact norm_gnomonicChart _ _ hq₁ ht₁ v
            have H := hjets _ hw j hj
            exact ⟨H.1,(H.2.2 x.1.1).1,(H.2.2 x.2.1).2.2.1⟩)
        have hV' : (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) ≤ V :=
          measureReal_mono (closedBall_subset_closedBall (by linarith)) (isCompact_closedBall _ _).measure_lt_top.ne
        rw [← univ_prod_univ (α:=ActualGraphPoints S) (β:=ℝ),measureReal_prod_prod,measureReal_prod_four_univ,
          measureReal_restrict_apply_univ,Real.volume_real_Ioc,show (4:ℝ)-1/4=15/4 by norm_num,max_eq_left (by positivity)] at h
        simp only [← Complex.ofReal_mul] at h
        refine h.trans ?_
        calc
          _  ≤  (V*(1*C₁*p^J))*A*(raw*(15/4)) := by gcongr
          _ = (V*C₁*A*(15/4))*p^J*raw := by ring
          _  ≤  _ := by gcongr; dsimp [C]; linarith [mul_nonneg (mul_nonneg hA hA) (graphRadialCutoffConstant_nonneg J),mul_nonneg (mul_nonneg (mul_nonneg hV hC₁) hA) (by norm_num : (0:ℝ) ≤ 15/4),mul_nonneg (mul_nonneg (mul_nonneg hV hC₂) hA) (by norm_num : (0:ℝ) ≤ 15/4)]
      · have h₂ : τ < ‖e • retainedAngular ψ (e,((q₂:E),(x₂₀:E)))-e • retainedAngular ψ (e,((q₂:E),(y₂₀:E)))‖ := by
          by_contra h
          exact hnot ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,le_of_not_gt hr,le_of_not_gt h₁,le_of_not_gt h⟩
        have h := H₂ q₂ hq₂ T₂ ht₂ htr₂ hdim e he x₂₀ y₂₀ hτ hs hd hδ hδ1 hW hR h₂ hdiam₂
          ((mul_le_mul_of_nonneg_right ((le_max_right M₁ M₂).trans (le_max_right Mr _)) (by positivity)).trans hbudgeta)
          α μ₁ μ₂ ν₁ ν₂ (fun a=>(β₂ a:ℂ)) (fun q=>(β₁ q:ℂ)) b₂ c₂ (fun q=>b₁ q) (fun q=>c₁ q)
          hβ₂c (Complex.continuous_ofReal.measurable.comp hwt₁) hb₂ hc₂ hb₁ hc₁ hβ₂cn hβ₁cn hb₂B hc₂B hb₁B hc₁B
          (fun w hw=>actualGraph_chord_to_gnomonic_support (q₂:E) hq₂ T₂ ht₂ htr₂ hδ hδ1 β₂ hS₂ w (fun hz=>hw (by simpa [hz])))
          (by
            filter_upwards [hclose] with x hx
            refine ⟨hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.2,(hsmooth x.1.2).2.1,(hsmooth x.2.2).2.2.2,?_⟩
            intro v hv j hj
            have hw : gnomonicChart (q₂:E) T₂ v ∈ sphere (0:E) 1 := by
              rw [mem_sphere,dist_zero_right]; exact norm_gnomonicChart _ _ hq₂ ht₂ v
            have H := hjets _ hw j hj
            exact ⟨H.2.1,(H.2.2 x.1.2).2.1,(H.2.2 x.2.2).2.2.2⟩)
        have hV' : (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) ≤ V :=
          measureReal_mono (closedBall_subset_closedBall (by linarith)) (isCompact_closedBall _ _).measure_lt_top.ne
        rw [← univ_prod_univ (α:=ActualGraphPoints S) (β:=ℝ),measureReal_prod_prod,measureReal_prod_four_univ,
          measureReal_restrict_apply_univ,Real.volume_real_Ioc,show (4:ℝ)-1/4=15/4 by norm_num,max_eq_left (by positivity)] at h
        simp only [← Complex.ofReal_mul] at h
        refine h.trans ?_
        calc
          _  ≤  (V*(1*C₂*p^J))*A*(raw*(15/4)) := by gcongr
          _ = (V*C₂*A*(15/4))*p^J*raw := by ring
          _  ≤  _ := by gcongr; dsimp [C]; linarith [mul_nonneg (mul_nonneg hA hA) (graphRadialCutoffConstant_nonneg J),mul_nonneg (mul_nonneg (mul_nonneg hV hC₁) hA) (by norm_num : (0:ℝ) ≤ 15/4),mul_nonneg (mul_nonneg (mul_nonneg hV hC₂) hA) (by norm_num : (0:ℝ) ≤ 15/4)]
  · rw [actualGraphFourTransforms_null_actual ψ e R α μ₁ μ₂ ν₁ ν₂ w₁ w₂
      (fun q=>b₁ q) (fun q=>b₂ q) (fun q=>c₁ q) (fun q=>c₂ q) hwt₁ hwt₂
      (fun q=>(hβ₁B q).1) (fun q=>(hβ₂B q).1) (fun q=>(hβ₁B q).2) (fun q=>(hβ₂B q).2)
      hb₁ hb₂ hc₁ hc₂ hb₁B hb₂B hc₁B hc₂B ha,norm_zero]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg hp _)) hraw
end
end Falconer
