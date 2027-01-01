import Falconer.ActualShellGlobalPhysical
import Falconer.ActualShellGlobalChartJets
import Falconer.ActualShellSphereTag

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace BigOperators ENNReal Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [HasContDiffBump (ShellAngularParameter E V × ShellPairSpace E)] [HasContDiffBump E]

def shellActualSphereLift (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (a : E×E→ℂ) (W : ℝ) (z : E×E) : ℂ :=
  η z.2 • normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) word
    (fun v => a (z.1,gnomonicChart e T v)) W (shellAxialInverse L z.2)

set_option maxHeartbeats 1500000 in
/-- The physical shell bound with the actual full-sphere independent
angle energy, and uniformly chosen angular lifts and geometric
constants before all cells, masks, measures and radial frequencies. -/
theorem actualShell_global_cell_sphere_energy {N j : ℕ}
    (Ψ : ℝ×(E×E)→ℝ)
    (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (he : ∀ i, ‖e i‖=1 ∧ ∀ z, ⟪e i,T i z⟫_ℝ=0)
    (hd : Module.finrank ℝ E=Module.finrank ℝ V+1)
    (A : Fin N→FixedFrameMorseParameter E×V→ℝ)
    (S : Fin N→ℕ→Finset (ZoomInverseWord V))
    (g : Fin N→ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (χ h : Fin N→FixedFrameMorseParameter E→ℝ)
    (U : Fin N→Set (FixedFrameMorseParameter E)) (hU : ∀ i, IsOpen (U i))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (U i)) (hpos : ∀ i, ∀ q∈U i, 0<h i q)
    (hχ : ∀ i, tsupport (χ i) ⊆ U i) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hAout : ∀ i, ∀ q∉tsupport (χ i), ∀ θ, A i (q,θ)=0)
    (hg : ∀ i t w, ContDiff ℝ ∞ (g i t w))
    (M : ℝ) (hM : 0≤M) (hAcut : ∀ i q θ, M<‖θ‖ → A i (q,θ)=0)
    {J : Set (ShellAngularParameter E V × ShellPairSpace E)} (hJ : IsCompact J)
    (hsep : ∀ z∈J, shellLocalDiff (shellAngularPairInput z) ≠ 0)
    : ∃ (η : Fin N→E→ℝ) (L : Fin N→(ℝ×V)≃L[ℝ] E),
      (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) ∧
      (∀ i θ, θ∈closedBall (0:V) M → η i (gnomonicChart (e i) (T i) θ)=1) ∧
      (∀ i t z, L i (t,z)=t • e i+T i z) ∧
      (∀ i, tsupport (η i)⊆{w | 0<((L i).symm w).1}) ∧
      ∃ Cgeom≥(0:ℝ), ∀ (p : ℝ×ℝ×E×E) (D : E×E→ℝ) (Φ : E×E→ℝ)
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
    (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (hs₁ : ∀ x, ContDiff ℝ ∞ (fun w => a₁ (x,w)))
    (hs₂ : ∀ x, ContDiff ℝ ∞ (fun w => a₂ (x,w)))

    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hBm : MeasurableSet B) (hμ : ∀ᵐ u ∂μ, u∈B) (hν : ∀ᵐ v ∂ν, v∈B)
    (hΦ : Measurable Φ)
    {R W a b : ℝ} (hP : 0<p.1*p.2.1) (hR : 0<R) (hW : 1≤W)
    (ha : 0≤a) (hb : 0≤b)
    (hcontract : W^2/((R/2)*(p.1*p.2.1))≤1)
    (hlen : ∀ i t, ∀ w∈S i t, w.length≤2*t)
    (hj₁ : ∀ x w, ‖w‖=1 → ∀ k≤2*j, ‖iteratedFDeriv ℝ k (fun v => a₁ (x,v)) w‖≤a*W^k)
    (hj₂ : ∀ x w, ‖w‖=1 → ∀ k≤2*j, ‖iteratedFDeriv ℝ k (fun v => a₂ (x,v)) w‖≤b*W^k)
    (Ψrad : ℝ→ℝ) (hΨrad : Measurable Ψrad) (hΨone : ∀ r∈Icc (1/2:ℝ) 2, 1≤Ψrad r) (C : ℝ≥0∞)
    (hH : ∀ i : ShellWordTag S j, ∀ ξ : ShellPairSpace E,
      let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
      let b₁ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.1 a₁ W
      let b₂ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.2 a₂ W
      (∫⁻ r, (∫⁻ w, ‖modulatedEmbeddedEndpoint μ shellEmbedLeft
          (shellCellSphereSignedMask b₁ (shellCellSpherePhase₁ p Φ)) r ξ w‖ₑ^2 ∂(volume : Measure E).toSphere) *
        (∫⁻ w, ‖modulatedEmbeddedEndpoint ν shellEmbedRight
          (shellCellSphereSignedMask b₂ (shellCellSpherePhase₂ p Φ)) r (-ξ) w‖ₑ^2 ∂(volume : Measure E).toSphere)
        ∂(volume.withDensity (fun r => ENNReal.ofReal (Ψrad (r/R))))) ≤ C)
    (w₀ : FixedFrameMorseParameter E→E)
    (hDm : Measurable D)
    (hwm : Measurable w₀)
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
            ((separationMeasure (V:=ShellPairSpace E) univ)^2*((ENNReal.ofReal Cgeom)^2*((shellGnomonicEnergyCost (Module.finrank ℝ E) M)^2*C)))))+
          ENNReal.ofReal (((Cinv*d₀^(-(n:ℝ)/2))*amp)^2*Q^(-Tloss))) := by
  classical
  obtain ⟨Cgeom,hCgeom,Hphys⟩ := actualShell_global_cell_physical_energy (j:=j) Ψ e T A S g χ h U hU hh hpos hχ hA hAout hg M hAcut hJ hsep
  obtain ⟨Cjet,hCjet,Hjet⟩ := shellCell_global_ambient_mask_jets (E:=V) (V:=E) (2*j)
  choose η hη hηc L hL hsupp hη1 Hlift using fun i =>
    shell_gnomonic_derivative_mask_extension (e i) (T i) (he i).1 (he i).2 hd M
  refine ⟨η,L,fun i => ⟨hη i,hηc i⟩,hη1,hL,hsupp,Cgeom,hCgeom,?_⟩
  intro p D Φ B hB hD hphase hphase₁ hphase₂ a₁ a₂ ha₁ ha₂ hs₁ hs₂ μ ν instμ instν hBm hμ hν hΦ R W a b hP hR hW ha hb hcontract hlen hj₁ hj₂ Ψrad hΨrad hΨone C hH w₀ hDm hwm Q q δ K Loss Tloss amp Cinv W' d₀ hQ hq hqcontr hbudget hamp hCinv hW' hd₀ hLoss hbound hgeom
  let c := shellGnomonicEnergyCost (Module.finrank ℝ E) M
  let ρ := volume.withDensity (fun r => ENNReal.ofReal (Ψrad (r/R)))
  letI : SFinite ρ := by dsimp [ρ]; infer_instance
  have hH' (i : ShellWordTag S j) (ξ : ShellPairSpace E) :
      let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
      let axis := fun k => stdOrthonormalBasis ℝ V k
      (∫⁻ r, ∫⁻ θ : V×V,
        ‖modulatedEmbeddedEndpoint μ shellEmbedLeft
          (shellSignedEndpointMask axis spl.1 (shellCellAngularMask e T a₁ i.1) (shellCellPhase₁ p Φ e T i.1) W) r ξ θ.1‖ₑ^2 *
        ‖modulatedEmbeddedEndpoint ν shellEmbedRight
          (shellSignedEndpointMask axis spl.2 (shellCellAngularMask e T a₂ i.1) (shellCellPhase₂ p Φ e T i.1) W) r (-ξ) θ.2‖ₑ^2
        ∂((volume : Measure V).restrict (closedBall (0:V) M)).prod ((volume : Measure V).restrict (closedBall (0:V) M)) ∂ρ) ≤ c^2*C := by
    dsimp only
    let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
    let axis := fun k => stdOrthonormalBasis ℝ V k
    let b₁ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.1 a₁ W
    let b₂ := shellActualSphereLift (η i.1) (L i.1) (e i.1) (T i.1) spl.2 a₂ W
    obtain ⟨hb₁,_,he₁⟩ := Hlift i.1 _ axis spl.1 a₁ ha₁ hs₁ W
    obtain ⟨hb₂,_,he₂⟩ := Hlift i.1 _ axis spl.2 a₂ ha₂ hs₂ W
    have HH := shellCell_sphere_tag_energy e T he hd hM p Φ hΦ i.1 spl.1 spl.2 a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hs₁ hs₂ W he₁ he₂ ρ μ ν ξ
    exact HH.trans (mul_le_mul_left' (hH i ξ) _)
  exact Hphys p D Φ B hB hD hphase hphase₁ hphase₂ a₁ a₂
    (fun i x => (hs₁ x).comp (gnomonicChart_contDiff (e i) (T i)))
    (fun i x => (hs₂ x).comp (gnomonicChart_contDiff (e i) (T i))) μ ν hBm hμ hν
    (shellCell_angularMask_measurable e T a₁ ha₁) (shellCell_angularMask_measurable e T a₂ ha₂)
    (fun i => (shellCell_phase_measurable p Φ hΦ e T i).1) (fun i => (shellCell_phase_measurable p Φ hΦ e T i).2)
    hP hR hW (mul_nonneg hCjet ha) (mul_nonneg hCjet hb) hcontract hlen
    (fun i x u k hk => Hjet (e i) (T i) (he i).1 (he i).2 _ (hs₁ x) hW ha (hj₁ x) u k hk)
    (fun i x u k hk => Hjet (e i) (T i) (he i).1 (he i).2 _ (hs₂ x) hW hb (hj₂ x) u k hk)
    Ψrad hΨrad hΨone (c^2*C) hH' w₀ hDm (shellCell_stationary_symbol_measurable p w₀ hwm a₁ a₂ ha₁ ha₂)
    hQ hq hqcontr hbudget hamp hCinv hW' hd₀ hLoss hbound hgeom
end
end Falconer
