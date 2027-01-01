import Falconer.ActualShellWordEnergyInputs

open Set MeasureTheory Filter
open scoped ContDiff ENNReal BigOperators Topology
namespace Falconer
noncomputable section
section Energy
variable {X Y ι I : Type*} {V H : Type}
  [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Fintype ι]

/-- The finite physical inverse word sum with the actual normalized
endpoint derivatives and signed phases, measured against the full
independent-angle energy. All boundedness and measurability
conditions for the Fourier coefficients and angular derivatives
are consequences of the constructed kernels and given jet bounds. -/
theorem actualShell_finite_normalized_word_energy
    (ρ : Measure ℝ) [SFinite ρ] (σ : Measure V) [IsFiniteMeasure σ]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ex : X→H) (ey : Y→H) (hex : Measurable ex) (hey : Measurable ey)
    (s : Finset ι) (axis : ι → I → V) (haxis : ∀ i k, ‖axis i k‖=1)
    (wl wr : ι → List I) (t l : ι → ℕ) (hlen : ∀ i, l i≤2*t i)
    (f₁ : ι → X×V → ℂ) (f₂ : ι → Y×V → ℂ)
    (hf₁ : ∀ i, Measurable (f₁ i)) (hf₂ : ∀ i, Measurable (f₂ i))
    (hs₁ : ∀ i x, ContDiff ℝ ∞ (fun u => f₁ i (x,u)))
    (hs₂ : ∀ i y, ContDiff ℝ ∞ (fun u => f₂ i (y,u)))
    (phase₁ : ι → (ℝ×V)×X → ℂ) (phase₂ : ι → (ℝ×V)×Y → ℂ)
    (hp₁ : ∀ i, Measurable (phase₁ i)) (hp₂ : ∀ i, Measurable (phase₂ i))
    (hpb₁ : ∀ i z, ‖phase₁ i z‖≤1) (hpb₂ : ∀ i z, ‖phase₂ i z‖≤1)
    {P R W a b : ℝ} (hP : 0<P) (hR : 0<R) (hW : 1≤W) (ha : 0≤a) (hb : 0≤b)
    (hq : W^2/((R/2)*P)≤1)
    (hj₁ : ∀ i x u, ‖iteratedFDeriv ℝ (wl i).length (fun v => f₁ i (x,v)) u‖≤a*W^(wl i).length)
    (hj₂ : ∀ i x u, ‖iteratedFDeriv ℝ (wr i).length (fun v => f₂ i (x,v)) u‖≤b*W^(wr i).length)
    (F : ι → V→H→ℂ) (hF : ∀ i, ContDiff ℝ ∞ (Function.uncurry (F i)))
    (hFc : ∀ i, ∃ K : Set (V×H), IsCompact K ∧ ∀ p∉K, F i p.1 p.2=0)
    (C : ℝ≥0∞)
    (hH : ∀ i∈s, ∀ ξ : H,
      (∫⁻ r, ∫⁻ p : V×V,
        ‖modulatedEmbeddedEndpoint μ ex (shellSignedEndpointMask (axis i) (wl i) (f₁ i) (phase₁ i) W) r ξ p.1‖ₑ^2 *
        ‖modulatedEmbeddedEndpoint ν ey (shellSignedEndpointMask (axis i) (wr i) (f₂ i) (phase₂ i) W) r (-ξ) p.2‖ₑ^2
          ∂σ.prod σ ∂ρ) ≤ C) :
    ∃ Cgeom≥(0:ℝ), let Main := fun r => ∑ i∈s, shellTruncatedRadialWord P R W (t i) (l i) r *
      (∫ θ, ∫ z : X×Y, F i θ (ex z.1+ey z.2) *
        shellSignedEndpointMask (axis i) (wl i) (f₁ i) (phase₁ i) W ((r,θ),z.1) *
        star (shellSignedEndpointMask (axis i) (wr i) (f₂ i) (phase₂ i) W ((r,θ),z.2)) ∂μ.prod ν ∂σ);
    (∫⁻ r, ‖Main r‖ₑ^2 ∂ρ) ≤
      2*((s.card:ℝ≥0∞)^2*((separationMeasure (V:=H) univ)^2*((ENNReal.ofReal Cgeom)^2*C))) := by
  classical
  obtain ⟨Cgeom,hCgeom,Hgeom⟩ := actualShell_global_fourier_envelope (P:=V) (W:=H) F hF hFc
  let A := fun i => shellSignedEndpointMask (axis i) (wl i) (f₁ i) (phase₁ i) W
  let B := fun i => shellSignedEndpointMask (axis i) (wr i) (f₂ i) (phase₂ i) W
  have hc₁ : ∀ i θ, HasCompactSupport (F i θ) := by
    intro i θ
    obtain ⟨K,hK,hzero⟩ := hFc i
    have hP := hK.image continuous_snd
    apply hP.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hP.isClosed
    intro x hx
    by_contra hn
    exact hx (hzero (θ,x) (fun h => hn ⟨(θ,x),h,rfl⟩))
  have hmeas : ∀ i, Measurable (fun p : V×H => separatedCoefficient (F i p.1) p.2) := by
    intro i
    obtain ⟨K,hK,hzero⟩ := hFc i
    have hL := hK.image continuous_snd
    exact (continuous_joint_separatedCoefficient hL (hF i).continuous
      (fun p x hx => hzero (p,x) (fun h => hx ⟨(p,x),h,rfl⟩))).measurable
  refine ⟨Cgeom,hCgeom,?_⟩
  exact actualCompact_derivative_pair_energy ρ σ μ ν ex ey hex hey s A B
    (fun i _ => shellSignedEndpointMask_measurable (axis i) (wl i) (f₁ i) (phase₁ i) W (hf₁ i) (hs₁ i) (hp₁ i))
    (fun i _ => shellSignedEndpointMask_measurable (axis i) (wr i) (f₂ i) (phase₂ i) W (hf₂ i) (hs₂ i) (hp₂ i))
    ha hb
    (fun i _ z => shellSignedEndpointMask_bound (axis i) (haxis i) (wl i) (f₁ i) (phase₁ i) ha hW (hs₁ i) (hj₁ i) (hpb₁ i) z)
    (fun i _ z => shellSignedEndpointMask_bound (axis i) (haxis i) (wr i) (f₂ i) (phase₂ i) hb hW (hs₂ i) (hj₂ i) (hpb₂ i) z)
    F
    (fun i _ θ => (hF i).comp (contDiff_const.prodMk contDiff_id))
    (fun i _ => hc₁ i) (fun i _ => hmeas i) hCgeom
    (fun i _ p => Hgeom i p.1 p.2) C hH
    (fun i => shellTruncatedRadialWord P R W (t i) (l i))
    (fun i _ => shellTruncatedRadialWord_measurable P R W (t i) (l i))
    (fun i _ r => by
      rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (shellTruncatedRadialWord_bound hP hR hW (hlen i) hq r))

end Energy
end
end Falconer
