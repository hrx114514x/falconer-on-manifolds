import Falconer.ActualShellGlobalKernel
import Falconer.ActualShellCellEnergy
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
theorem actualShell_global_cell_main_energy {N j : ℕ}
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
    (ρ : Measure ℝ) [SFinite ρ] (C : ℝ≥0∞)
    (hH : ∀ i : ShellWordTag S j, ∀ ξ : ShellPairSpace E,
      let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
      let axis := fun k => stdOrthonormalBasis ℝ V k
      (∫⁻ r, ∫⁻ θ : V×V,
        ‖modulatedEmbeddedEndpoint μ shellEmbedLeft
          (shellSignedEndpointMask axis spl.1 (shellCellAngularMask e T a₁ i.1) (shellCellPhase₁ p Φ e T i.1) W) r ξ θ.1‖ₑ^2 *
        ‖modulatedEmbeddedEndpoint ν shellEmbedRight
          (shellSignedEndpointMask axis spl.2 (shellCellAngularMask e T a₂ i.1) (shellCellPhase₂ p Φ e T i.1) W) r (-ξ) θ.2‖ₑ^2
        ∂((volume : Measure V).restrict (closedBall (0:V) M)).prod ((volume : Measure V).restrict (closedBall (0:V) M)) ∂ρ) ≤ C),
      let Main := shellCellMainAggregate p D Ψ e T A S g a₁ a₂ j μ ν R
      Measurable Main ∧
      (∀ r∈Icc (R/2) (2*R), Integrable (shellCellMain p D Ψ e T A S g a₁ a₂ j r) (μ.prod ν)) ∧
      (∫⁻ r, ‖Main r‖ₑ^2 ∂ρ) ≤
      2*((Fintype.card (ShellWordTag S j):ℝ≥0∞)^2*
      ((separationMeasure (V:=ShellPairSpace E) univ)^2*((ENNReal.ofReal Cgeom)^2*C))) := by
  classical
  obtain ⟨Fg,hFg,hFcg,Cgeom,hCgeom,hqgeom,hFeg⟩ := actualShell_global_cell_kernel_identity (j:=j) Ψ e T A S g χ h U hU hh hpos hχ hA hAout hg M hAcut hJ hsep
  refine ⟨Cgeom,hCgeom,?_⟩
  intro p D Φ B hB hD hphase hphase₁ hphase₂ a₁ a₂ ha₁ ha₂ μ ν instμ instν hBm hμ hν hf₁ hf₂ hp₁ hp₂ R W a b hP hR hW ha hb hcontract hlen hj₁ hj₂ ρ instρ C hH
  let F (i : ShellWordTag S j) (θ : V) := Fg i (p,θ)
  have hF (i : ShellWordTag S j) : ContDiff ℝ ∞ (Function.uncurry (F i)) :=
    (hFg i).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hFc (i : ShellWordTag S j) : ∃ K : Set (V×ShellPairSpace E), IsCompact K ∧ ∀ z∉K, F i z.1 z.2=0 := by
    obtain ⟨K,hK,hzero⟩ := hFcg i
    let K' := (fun z : ShellAngularParameter E V×ShellPairSpace E => (z.1.2,z.2)) '' K
    exact ⟨K',hK.image (continuous_fst.snd.prodMk continuous_snd),
      fun z hz => hzero ((p,z.1),z.2) (fun hz' => hz ⟨((p,z.1),z.2),hz',rfl⟩)⟩
  have hFe := hFeg p D Φ B hB hD hphase hphase₁ hphase₂ a₁ a₂ ha₁ ha₂
  let ι := ShellWordTag S j
  let σ := (volume : Measure V).restrict (closedBall (0:V) M)
  letI : IsFiniteMeasure σ := ⟨by simp [σ, (isCompact_closedBall (0:V) M).measure_lt_top]⟩
  let axis := fun k => stdOrthonormalBasis ℝ V k
  let wl (i : ι) := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2].1
  let wr (i : ι) := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2].2
  let t (i : ι) := i.2.1.1
  let l (i : ι) := i.2.2.1.1.length
  have hlt (i : ι) : l i≤2*t i := hlen i.1 i.2.1.1 _ i.2.2.1.2
  have hleft (i : ι) : (wl i).length≤2*j := by
    have H := endpointWordSplits_order _ _ (shellWordTag_split_mem S i)
    change (wl i).length+(wr i).length=l i at H
    have hi : t i < j := i.2.1.2
    have hli := hlt i
    omega
  have hright (i : ι) : (wr i).length≤2*j := by
    have H := endpointWordSplits_order _ _ (shellWordTag_split_mem S i)
    change (wl i).length+(wr i).length=l i at H
    have hi : t i < j := i.2.1.2
    have hli := hlt i
    omega
  let A' (i : ι) := shellSignedEndpointMask axis (wl i) (shellCellAngularMask e T a₁ i.1) (shellCellPhase₁ p Φ e T i.1) W
  let B' (i : ι) := shellSignedEndpointMask axis (wr i) (shellCellAngularMask e T a₂ i.1) (shellCellPhase₂ p Φ e T i.1) W
  have hA' (i : ι) : Measurable (A' i) :=
    shellSignedEndpointMask_measurable _ _ _ _ W (hf₁ i.1) (ha₁ i.1) (hp₁ i.1)
  have hB' (i : ι) : Measurable (B' i) :=
    shellSignedEndpointMask_measurable _ _ _ _ W (hf₂ i.1) (ha₂ i.1) (hp₂ i.1)
  have hpb₁ (i : Fin N) (z : (ℝ×V)×E) : ‖shellCellPhase₁ p Φ e T i z‖≤1 := by simp [shellCellPhase₁,norm_realPhaseExp]
  have hpb₂ (i : Fin N) (z : (ℝ×V)×E) : ‖shellCellPhase₂ p Φ e T i z‖≤1 := by simp [shellCellPhase₂,norm_realPhaseExp]
  have haxis (k : Fin (Module.finrank ℝ V)) : ‖axis k‖=1 :=
    (stdOrthonormalBasis ℝ V).orthonormal.norm_eq_one k
  have hAb (i : ι) (z : (ℝ×V)×E) : ‖A' i z‖≤a :=
    shellSignedEndpointMask_bound _ haxis _ _ _ ha hW (ha₁ i.1)
      (fun x u => hj₁ i.1 x u _ (hleft i)) (hpb₁ i.1) z
  have hBb (i : ι) (z : (ℝ×V)×E) : ‖B' i z‖≤b :=
    shellSignedEndpointMask_bound _ haxis _ _ _ hb hW (ha₂ i.1)
      (fun x u => hj₂ i.1 x u _ (hright i)) (hpb₂ i.1) z
  let K (i : ι) (r : ℝ) (z : V×(E×E)) :=
    F i z.1 (shellEmbedLeft z.2.1+shellEmbedRight z.2.2)*A' i ((r,z.1),z.2.1)*
      star (B' i ((r,z.1),z.2.2))
  have hK (i : ι) : Measurable (fun z : ℝ×(V×(E×E)) => K i z.1 z.2) := by
    unfold K
    have hgeom : Measurable (fun z : ℝ×(V×(E×E)) =>
      F i z.2.1 (shellEmbedLeft z.2.2.1+shellEmbedRight z.2.2.2)) :=
      (hF i).continuous.measurable.comp (measurable_snd.fst.prodMk
        ((shellEmbedLeft_smooth.continuous.measurable.comp measurable_snd.snd.fst).add
          (shellEmbedRight_smooth.continuous.measurable.comp measurable_snd.snd.snd)))
    exact (hgeom.mul ((hA' i).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst))).mul
      (Complex.continuous_conj.measurable.comp ((hB' i).comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.snd)))
  have hKb (i : ι) : ∃ B₀:ℝ, ∀ r z, ‖K i r z‖≤B₀ := by
    obtain ⟨L,hL,hLzero⟩ := hFc i
    obtain ⟨b₀,hb₀⟩ := hL.bddAbove_image ((hF i).continuous.norm.continuousOn)
    have hbound (θ : V) (z : ShellPairSpace E) : ‖F i θ z‖≤|b₀| := by
      by_cases hz : (θ,z)∈L
      · exact (hb₀ ⟨(θ,z),hz,rfl⟩).trans (le_abs_self _)
      · simp [hLzero (θ,z) hz]
    refine ⟨|b₀| * a * b,fun r z => ?_⟩
    unfold K
    rw [norm_mul,norm_mul,norm_star]
    gcongr
    · exact hbound _ _
    · exact hAb _ _
    · exact hBb _ _
  let c (i : ι) := shellTruncatedRadialWord (p.1*p.2.1) R W (t i) (l i)
  let Main := fun r => ∑ i : ι, c i r * ∫ θ, ∫ z, K i r (θ,z) ∂μ.prod ν ∂σ
  have hmainm : Measurable Main := by
    unfold Main
    apply Finset.measurable_sum
    intro i hi
    apply (shellTruncatedRadialWord_measurable _ _ _ _ _).mul
    have H₁ : Measurable (fun z : (ℝ×V)×(E×E) => K i z.1.1 (z.1.2,z.2)) :=
      (hK i).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have H₂ := H₁.stronglyMeasurable.integral_prod_right' (ν:=μ.prod ν)
    exact (H₂.integral_prod_right' (ν:=σ)).measurable
  have hpair (r : ℝ) (hr : r∈Icc (R/2) (2*R)) :
      Integrable (shellCellMain p D Ψ e T A S g a₁ a₂ j r) (μ.prod ν) ∧
        (∫ z, shellCellMain p D Ψ e T A S g a₁ a₂ j r z ∂μ.prod ν) = Main r := by
    apply actualShell_integrate_tag_identity μ ν σ (fun i => K i r) (fun i => c i r)
    · intro i
      exact (hK i).comp (measurable_const.prodMk measurable_id)
    · intro i
      obtain ⟨B₀,hB₀⟩ := hKb i
      exact ⟨B₀,hB₀ r⟩
    · have hμ' : ∀ᵐ z ∂μ.prod ν, z.1∈B := (Measure.ae_prod_iff_ae_ae (hBm.preimage measurable_fst)).mpr (hμ.mono (fun _ hu => Filter.Eventually.of_forall (fun _ => hu)))
      have hν' : ∀ᵐ z ∂μ.prod ν, z.2∈B := (Measure.ae_prod_iff_ae_ae (hBm.preimage measurable_snd)).mpr (Filter.Eventually.of_forall (fun _ => hν))
      filter_upwards [hμ',hν'] with z hz₁ hz₂
      rw [hFe z.1 hz₁ z.2 hz₂ (lt_of_lt_of_le zero_lt_one hW)]
      apply integral_congr_ae
      filter_upwards with θ
      apply Finset.sum_congr rfl
      intro i hi
      unfold c shellTruncatedRadialWord K
      rw [if_pos hr]
      ring
  have heq : shellCellMainAggregate p D Ψ e T A S g a₁ a₂ j μ ν R = Main := by
    funext r
    by_cases hr : r∈Icc (R/2) (2*R)
    · simpa [shellCellMainAggregate,hr] using (hpair r hr).2
    · simp only [shellCellMainAggregate,if_neg hr,Main,c,shellTruncatedRadialWord,zero_mul,Finset.sum_const_zero]
  have hc₁ : ∀ i : ι, ∀ θ, HasCompactSupport (F i θ) := by
    intro i θ
    obtain ⟨L,hL,hzero⟩ := hFc i
    have hL' := hL.image continuous_snd
    apply hL'.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hL'.isClosed
    intro x hx
    by_contra hn
    exact hx (hzero (θ,x) (fun h => hn ⟨(θ,x),h,rfl⟩))
  have hmeas (i : ι) : Measurable (fun p : V×ShellPairSpace E => separatedCoefficient (F i p.1) p.2) := by
    obtain ⟨L,hL,hzero⟩ := hFc i
    have hL' := hL.image continuous_snd
    exact (continuous_joint_separatedCoefficient hL' (hF i).continuous
      (fun p x hx => hzero (p,x) (fun h => hx ⟨(p,x),h,rfl⟩))).measurable
  have henergy := actualCompact_derivative_pair_energy ρ σ μ ν shellEmbedLeft shellEmbedRight
    shellEmbedLeft_smooth.continuous.measurable shellEmbedRight_smooth.continuous.measurable
    (Finset.univ : Finset ι) A' B' (fun i _ => hA' i) (fun i _ => hB' i)
    ha hb (fun i _ => hAb i) (fun i _ => hBb i)
    F (fun i _ θ => (hF i).comp (contDiff_const.prodMk contDiff_id)) (fun i _ => hc₁ i)
    (fun i _ => hmeas i) hCgeom
    (fun i _ z => hqgeom i (p,z.1) z.2) C (fun i _ => hH i)
    c (fun i _ => shellTruncatedRadialWord_measurable _ _ _ _ _)
    (fun i _ r => by
      rw [← ofReal_norm_eq_enorm,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (shellTruncatedRadialWord_bound hP hR hW (hlt i) hcontract r))
  dsimp only
  rw [heq]
  exact ⟨hmainm,fun r hr => (hpair r hr).1,by simpa only [Finset.card_univ] using henergy⟩
end
end Falconer
