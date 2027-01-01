import Falconer.ActualShellGlobalEnergy
import Falconer.ActualShellTargetEnergy

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace BigOperators ENNReal Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (ShellAngularParameter E V × ShellPairSpace E)]

set_option maxHeartbeats 1000000 in
/-- The actual physical distance transform of the two stationary endpoint
masks is controlled by the independent-angle energy of the finite
normalized derivative list plus the arbitrary-power inverse residual.
The frame, distance-ratio, phase and inverse error premises are the
outputs of the intrinsic positive inverse partition. -/
theorem actualShell_global_cell_physical_energy {N j : ℕ}
    (Ψ : ℝ×(E×E)→ℝ)
    (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (A : Fin N→FixedFrameMorseParameter E×V→ℝ)
    (S : Fin N→ℕ→Finset (ZoomInverseWord V))
    (g : Fin N→ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (χ h : Fin N→FixedFrameMorseParameter E→ℝ)
    (U : Fin N→Set (FixedFrameMorseParameter E)) (hU : ∀ i, IsOpen (U i))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (U i)) (hpos : ∀ i, ∀ q∈U i, 0<h i q)
    (hχ : ∀ i, tsupport (χ i) ⊆ U i) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hAout : ∀ i, ∀ q∉tsupport (χ i), ∀ θ, A i (q,θ)=0)
    (hg : ∀ i t w, ContDiff ℝ ∞ (g i t w))
    (M : ℝ) (hAcut : ∀ i q θ, M<‖θ‖ → A i (q,θ)=0)
    {J : Set (ShellAngularParameter E V × ShellPairSpace E)} (hJ : IsCompact J)
    (hsep : ∀ z∈J, shellLocalDiff (shellAngularPairInput z) ≠ 0)
    : ∃ Cgeom≥(0:ℝ), ∀ (p : ℝ×ℝ×E×E) (D : E×E→ℝ) (Φ : E×E→ℝ)
    (B : Set E) (hB : ∀ u∈B, ∀ v∈B, ∀ θ∈closedBall (0:V) M,
      ((p,θ),shellEmbedLeft u+shellEmbedRight v)∈J)
    (hD : ∀ i, ∀ u∈B, ∀ v∈B, shellCellFrame p (u,v) ∈ tsupport (χ i) →
      D (u,v) = (p.1*p.2.1)*shellDistanceRatio (h i) (shellPairInput p (shellEmbedLeft u+shellEmbedRight v)))
    (hphase : ∀ i, ∀ u∈B, ∀ v∈B, ∀ θ∈closedBall (0:V) M,
      let q := shellCellFrame p (u,v)
      q∈tsupport (χ i) →
        Φ (gnomonicChart (e i) (T i) θ,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))) -
        Φ (gnomonicChart (e i) (T i) θ,p.1 • (p.2.2.1+p.2.1 • u)) =
        (q.1*q.2.2.1)*zoomInversePhase Ψ q (gnomonicChart (e i) (T i) θ))
    (hphase₁ : ∀ i, ∀ u∈B, ∀ r, Continuous (fun θ => shellCellPhase₁ p Φ e T i ((r,θ),u)))
    (hphase₂ : ∀ i, ∀ v∈B, ∀ r, Continuous (fun θ => shellCellPhase₂ p Φ e T i ((r,θ),v)))
    (a₁ a₂ : E×E→ℂ)
    (ha₁ : ∀ i u, ContDiff ℝ ∞ (fun θ => shellCellAngularMask e T a₁ i (u,θ)))
    (ha₂ : ∀ i v, ContDiff ℝ ∞ (fun θ => shellCellAngularMask e T a₂ i (v,θ)))

    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hBm : MeasurableSet B) (hμ : ∀ᵐ u ∂μ, u∈B) (hν : ∀ᵐ v ∂ν, v∈B)
    (hf₁ : ∀ i, Measurable (shellCellAngularMask e T a₁ i))
    (hf₂ : ∀ i, Measurable (shellCellAngularMask e T a₂ i))
    (hp₁ : ∀ i, Measurable (shellCellPhase₁ p Φ e T i))
    (hp₂ : ∀ i, Measurable (shellCellPhase₂ p Φ e T i))
    {R W a b : ℝ} (hP : 0<p.1*p.2.1) (hR : 0<R) (hW : 1≤W)
    (ha : 0≤a) (hb : 0≤b)
    (hcontract : W^2/((R/2)*(p.1*p.2.1))≤1)
    (hlen : ∀ i t, ∀ w∈S i t, w.length≤2*t)
    (hj₁ : ∀ i x u k, k≤2*j → ‖iteratedFDeriv ℝ k (fun v => shellCellAngularMask e T a₁ i (x,v)) u‖≤a*W^k)
    (hj₂ : ∀ i x u k, k≤2*j → ‖iteratedFDeriv ℝ k (fun v => shellCellAngularMask e T a₂ i (x,v)) u‖≤b*W^k)
    (Ψrad : ℝ→ℝ) (hΨrad : Measurable Ψrad) (hΨone : ∀ r∈Icc (1/2:ℝ) 2, 1≤Ψrad r) (C : ℝ≥0∞)
    (hH : ∀ i : ShellWordTag S j, ∀ ξ : ShellPairSpace E,
      let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
      let axis := fun k => stdOrthonormalBasis ℝ V k
      (∫⁻ r, ∫⁻ θ : V×V,
        ‖modulatedEmbeddedEndpoint μ shellEmbedLeft
          (shellSignedEndpointMask axis spl.1 (shellCellAngularMask e T a₁ i.1) (shellCellPhase₁ p Φ e T i.1) W) r ξ θ.1‖ₑ^2 *
        ‖modulatedEmbeddedEndpoint ν shellEmbedRight
          (shellSignedEndpointMask axis spl.2 (shellCellAngularMask e T a₂ i.1) (shellCellPhase₂ p Φ e T i.1) W) r (-ξ) θ.2‖ₑ^2
        ∂((volume : Measure V).restrict (closedBall (0:V) M)).prod ((volume : Measure V).restrict (closedBall (0:V) M)) ∂(volume.withDensity (fun r => ENNReal.ofReal (Ψrad (r/R))))) ≤ C)

    (w₀ : FixedFrameMorseParameter E→E)
    (hDm : Measurable D)
    (hsm : Measurable (fun z : E×E => a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))))
    {Q q δ K L Tloss amp Cinv W' d₀ : ℝ}
    (hQ : 1≤Q) (hq : 0≤q) (hqcontr : q≤Q^(-δ))
    (hbudget : K+(L+Tloss)/2≤δ*(j:ℝ))
    (hamp : 0≤amp) (hCinv : 0≤Cinv) (hW' : W'^(Module.finrank ℝ V+2)≤Q^K)
    (hd₀ : 0<d₀)
    (hLoss : (p.1*p.2.1)*(volume.restrict (Icc (R/2) (2*R))).real univ*
      ((μ.real univ)*(ν.real univ))^2≤Q^L)
    (hbound : ∀ᵐ z ∂μ.prod ν, d₀≤(p.1*p.2.1)⁻¹*D z ∧
      ‖a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))‖≤amp)
    (hgeom : ∀ᵐ r ∂volume.restrict (Icc (R/2) (2*R)), ∀ᵐ z ∂μ.prod ν,
      0<r ∧ 0<D z ∧ d₀≤(p.1*p.2.1)⁻¹*D z ∧
      ‖shellCellMain p D Ψ e T A S g a₁ a₂ j r z / zoomInverseG (Module.finrank ℝ V) (r*D z)-
        a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))‖ ≤
        Cinv*amp*q^j*W'^(Module.finrank ℝ V+2)),
      let P := (p.1*p.2.1)⁻¹
      let n := Module.finrank ℝ V
      ENNReal.ofReal P⁻¹*(∫⁻ r in Icc (R/2) (2*R),
        ‖shellPhysicalTargetAggregate μ ν D
          (fun z => a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))) n P r‖ₑ^2) ≤
        2*(ENNReal.ofReal ((2:ℝ)^n*((R/P)^(n+1)/R))*
          (2*((Fintype.card (ShellWordTag S j):ℝ≥0∞)^2*
            ((separationMeasure (V:=ShellPairSpace E) univ)^2*((ENNReal.ofReal Cgeom)^2*C))))+
          ENNReal.ofReal (((Cinv*d₀^(-(n:ℝ)/2))*amp)^2*Q^(-Tloss))) := by
  obtain ⟨Cgeom,hCgeom,Hmain⟩ := actualShell_global_cell_main_energy (j:=j) Ψ e T A S g χ h U hU hh hpos hχ hA hAout hg M hAcut hJ hsep
  refine ⟨Cgeom,hCgeom,?_⟩
  intro p D Φ B hB hD hphase hphase₁ hphase₂ a₁ a₂ ha₁ ha₂ μ ν instμ instν hBm hμ hν hf₁ hf₂ hp₁ hp₂ R W a b hP hR hW ha hb hcontract hlen hj₁ hj₂ Ψrad hΨrad hΨone C hH w₀ hDm hsm Q q δ K L Tloss amp Cinv W' d₀ hQ hq hqcontr hbudget hamp hCinv hW' hd₀ hLoss hbound hgeom
  let ρ := volume.withDensity (fun r => ENNReal.ofReal (Ψrad (r/R)))
  letI : SFinite ρ := by dsimp [ρ]; infer_instance
  obtain ⟨hM,hInt,hE⟩ := Hmain p D Φ B hB hD hphase hphase₁ hphase₂ a₁ a₂ ha₁ ha₂ μ ν hBm hμ hν hf₁ hf₂ hp₁ hp₂ hP hR hW ha hb hcontract hlen hj₁ hj₂ ρ C hH
  exact shellPhysical_target_energy μ ν D _ hDm hsm _ _ hM j (Module.finrank ℝ V)
    (inv_pos.mpr hP) hR Ψrad hΨrad hΨone hInt
    (fun r hr => by simp only [shellCellMainAggregate,if_pos hr]) _ hE
    hQ hq hqcontr hbudget hamp hCinv hW' hd₀ (by simpa only [inv_inv] using hLoss) hbound hgeom
end
end Falconer
