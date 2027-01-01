import Falconer.ActualShellResidualAlgebra
import Falconer.ActualShellCellBorel
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Derive the original pair-distance residual directly from the
uniform intrinsic inverse stationary-phase theorem and the two
ambient endpoint mask jets, including the exact Gaussian quotient.
No error function or assumed pair error remains. -/
theorem shellCell_inverse_remainder_from_partition {N j : ℕ}
    (p : ℝ×ℝ×E×E) (D : E×E→ℝ)
    (Ψ : ℝ×(E×E)→ℝ) (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (A : Fin N→FixedFrameMorseParameter E×V→ℝ)
    (S : Fin N→ℕ→Finset (ZoomInverseWord V))
    (g : Fin N→ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (w₀ : FixedFrameMorseParameter E→E)
    (B : Set E) (hBm : MeasurableSet B) (C : Set (FixedFrameMorseParameter E))
    (hC : ∀ u∈B, ∀ v∈B, shellCellFrame p (u,v)∈C)
    (hunit : ∀ q∈C, ‖w₀ q‖=1)
    (hp : 0<p.1) (hs : 0<p.2.1)
    (hsep : ∀ u∈B, ∀ v∈B, shellLocalDiff (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))≠0)
    (Dist : FixedFrameMorseParameter E→ℝ)
    (hDist : ∀ u∈B, ∀ v∈B, D (u,v)=Dist (shellCellFrame p (u,v)))
    {R W a b d₀ q : ℝ} (hR : 0<R) (hW : 1≤W) (ha : 0≤a) (hb : 0≤b)
    (hd₀ : 0<d₀) (hd₁ : d₀≤1) (hq : 0≤q) (hq₁ : q≤1)
    (hDc : ∀ u∈B, ∀ v∈B, d₀*(p.1*p.2.1)≤D (u,v))
    (hcontract : W^2/((R/2)*(p.1*p.2.1)*d₀)≤q)
    (a₁ a₂ : E×E→ℂ)
    (hs₁ : ∀ x, ContDiff ℝ ∞ (fun w => a₁ (x,w)))
    (hs₂ : ∀ x, ContDiff ℝ ∞ (fun w => a₂ (x,w)))
    (hj₁ : ∀ x w, ‖w‖=1 → ∀ k≤4*j+(Module.finrank ℝ V+1),
      ‖iteratedFDeriv ℝ k (fun v => a₁ (x,v)) w‖≤a*W^k)
    (hj₂ : ∀ x w, ‖w‖=1 → ∀ k≤4*j+(Module.finrank ℝ V+1),
      ‖iteratedFDeriv ℝ k (fun v => a₂ (x,v)) w‖≤b*W^k)
    (Cinv : ℝ) (hCinv : 0≤Cinv)
    (HB : ∀ z∈C, 0<z.1 → 0<z.2.2.1 →
      ∀ a : E→ℂ, ContDiff ℝ ∞ a →
      ∀ {amp L freq : ℝ}, 0≤amp → 1≤L → 0<freq → L^2/(freq*Dist z)≤1 →
      (∀ w : E, ‖w‖=1 → ∀ t≤4*j+(Module.finrank ℝ V+1),
        ‖iteratedFDeriv ℝ t a w‖≤amp*L^t) →
      ‖(∑ i : Fin N, ∑ t∈Finset.range j,
        (((freq*Dist z)⁻¹:ℝ):ℂ)^t *
          (zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) z a (freq*(z.1*z.2.2.1)) t /
            zoomInverseG (Module.finrank ℝ V) (freq*Dist z))) - a (w₀ z)‖ ≤
        Cinv*amp*(L^2/(freq*Dist z))^j*L^(Module.finrank ℝ V+2))
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ u ∂μ, u∈B) (hν : ∀ᵐ v ∂ν, v∈B) :
    let amp := (2:ℝ)^(4*j+(Module.finrank ℝ V+1))*a*b
    let P := (p.1*p.2.1)⁻¹
    let sym := fun z : E×E => a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))
    W^2/((R/2)*(p.1*p.2.1))≤1 ∧ 0≤amp ∧
    (∀ᵐ z ∂μ.prod ν, d₀≤P*D z ∧ ‖sym z‖≤amp) ∧
    (∀ᵐ r ∂volume.restrict (Icc (R/2) (2*R)), ∀ᵐ z ∂μ.prod ν,
      0<r ∧ 0<D z ∧ d₀≤P*D z ∧
      ‖shellCellMain p D Ψ e T A S g a₁ a₂ j r z / zoomInverseG (Module.finrank ℝ V) (r*D z)-sym z‖ ≤
        Cinv*amp*q^j*W^(Module.finrank ℝ V+2)) := by
  dsimp only
  let P₀ := p.1*p.2.1
  let A₀ := (2:ℝ)^(4*j+(Module.finrank ℝ V+1))*a*b
  have hP : 0<P₀ := mul_pos hp hs
  have hAmp : 0≤A₀ := by positivity
  have hW₀ : 0<W := zero_lt_one.trans_le hW
  have hword : W^2/((R/2)*P₀)≤1 := (shellActual_inverse_contraction hP hR hd₀ hd₁ hq hq₁
    (le_refl (R/2)) (le_refl (d₀*P₀)) hcontract).2
  have hμ' : ∀ᵐ z ∂μ.prod ν, z.1∈B := (Measure.ae_prod_iff_ae_ae (hBm.preimage measurable_fst)).mpr
    (hμ.mono (fun _ h => Eventually.of_forall (fun _ => h)))
  have hν' : ∀ᵐ z ∂μ.prod ν, z.2∈B := (Measure.ae_prod_iff_ae_ae (hBm.preimage measurable_snd)).mpr
    (Eventually.of_forall (fun _ => hν))
  have hscale (z : E×E) (hz₁ : z.1∈B) (hz₂ : z.2∈B) : d₀≤P₀⁻¹*D z := by
    have H := hDc z.1 hz₁ z.2 hz₂
    change d₀≤P₀⁻¹*D z
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hP).mpr H
  have hjet (z : E×E) (w : E) (hw : ‖w‖=1) (k : ℕ) (hk : k≤4*j+(Module.finrank ℝ V+1)) :
      ‖iteratedFDeriv ℝ k (fun v => a₁ (z.1,v)*star (a₂ (z.2,v))) w‖≤A₀*W^k :=
    shellStationarySymbol_product_jets _ _ (hs₁ _) (hs₂ _) _ ha hb hW w
      (hj₁ _ w hw) (hj₂ _ w hw) k hk
  refine ⟨hword,hAmp,?_,?_⟩
  · filter_upwards [hμ',hν'] with z hz₁ hz₂
    refine ⟨hscale z hz₁ hz₂,?_⟩
    have H := hjet z (w₀ (shellCellFrame p z)) (hunit _ (hC _ hz₁ _ hz₂)) 0 (by omega)
    simpa using H
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (R/2) (2*R)) measurableSet_Icc] with r hr
    filter_upwards [hμ',hν'] with z hz₁ hz₂
    let f := shellCellFrame p z
    have hf : f∈C := hC _ hz₁ _ hz₂
    have hfp : 0<f.1 := by
      change 0<(shellRescaledFrame (shellPairInput p (shellEmbedLeft z.1+shellEmbedRight z.2))).1
      rw [shellPairInput_embedding]
      exact hp
    have hfs : 0<f.2.2.1 := by
      change 0<(shellRescaledFrame (shellPairInput p (shellEmbedLeft z.1+shellEmbedRight z.2))).2.2.1
      rw [shellPairInput_embedding]
      change 0<p.2.1*‖shellLocalDiff (p.1,p.2.1,p.2.2.1,p.2.2.2,z.1,z.2)‖
      have hn := hsep _ hz₁ _ hz₂
      rw [shellPairInput_embedding] at hn
      exact mul_pos hs (norm_pos_iff.mpr hn)
    have hr₀ : 0<r := (by positivity : 0<R/2).trans_le hr.1
    have hdz : 0<D z := (mul_pos hd₀ hP).trans_le (hDc _ hz₁ _ hz₂)
    have hq' : W^2/(r*D z)≤q := (shellActual_inverse_contraction hP hR hd₀ hd₁ hq hq₁ hr.1 (hDc _ hz₁ _ hz₂) hcontract).1
    have hh : D z=Dist f := hDist _ hz₁ _ hz₂
    have hc : W^2/(r*Dist f)≤1 := by rw [←hh]; exact hq'.trans hq₁
    have ha' : ContDiff ℝ ∞ (fun w => a₁ (z.1,w)*star (a₂ (z.2,w))) :=
      (hs₁ _).mul ((Complex.conjCLE : ℂ→L[ℝ] ℂ).contDiff.comp (hs₂ _))
    have H := HB f hf hfp hfs _ ha' hAmp hW hr₀ hc (fun w hw k hk => hjet z w hw k hk)
    rw [←hh] at H
    refine ⟨hr₀,hdz,hscale z hz₁ hz₂,?_⟩
    rw [shellCellMain_div_gaussian]
    change ‖(∑ i : Fin N, ∑ t∈Finset.range j,
      (((r*D z)⁻¹:ℝ):ℂ)^t *
        (zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) f
          (fun w => a₁ (z.1,w)*star (a₂ (z.2,w))) (r*(f.1*f.2.2.1)) t /
          zoomInverseG (Module.finrank ℝ V) (r*D z))) - (a₁ (z.1,w₀ f)*star (a₂ (z.2,w₀ f)))‖ ≤ _
    refine H.trans ?_
    have hpos : 0≤W^2/(r*D z) := by positivity
    gcongr

end
end Falconer
