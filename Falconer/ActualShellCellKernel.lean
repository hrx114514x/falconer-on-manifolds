import Falconer.ActualShellFrameKernel
import Falconer.ActualShellWordConj
import Falconer.ActualShellTagIntegral
import Falconer.ActualShellWordEnergy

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

abbrev shellCellFrame (p : ℝ×ℝ×E×E) (z : E×E) :=
  shellRescaledFrame (shellPairInput p (shellEmbedLeft z.1+shellEmbedRight z.2))

def shellCellMain {N : ℕ} (p : ℝ×ℝ×E×E) (D : E×E→ℝ)
    (Ψ : ℝ×(E×E)→ℝ) (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (A : Fin N→FixedFrameMorseParameter E×V→ℝ)
    (S : Fin N→ℕ→Finset (ZoomInverseWord V))
    (g : Fin N→ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (a₁ a₂ : E×E→ℂ) (j : ℕ) (r : ℝ) (z : E×E) : ℂ :=
  let q := shellCellFrame p z
  ∑ i : Fin N, ∑ t ∈ Finset.range j,
    (((r*D z)⁻¹:ℝ):ℂ)^t *
      zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) q
        (fun w => a₁ (z.1,w)*star (a₂ (z.2,w))) (r*(q.1*q.2.2.1)) t

def shellCellAngularMask {N : ℕ} (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (a : E×E→ℂ) (i : Fin N) (z : E×V) : ℂ :=
  a (z.1,gnomonicChart (e i) (T i) z.2)

def shellCellPhase₁ {N : ℕ} (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E) (i : Fin N) (z : (ℝ×V)×E) : ℂ :=
  star (realPhaseExp z.1.1 (Φ (gnomonicChart (e i) (T i) z.1.2,
    p.1 • (p.2.2.1+p.2.1 • z.2))))

def shellCellPhase₂ {N : ℕ} (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ)
    (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E) (i : Fin N) (z : (ℝ×V)×E) : ℂ :=
  star (realPhaseExp z.1.1 (Φ (gnomonicChart (e i) (T i) z.1.2,
    p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+z.2)))))

/-- Fixed physical cell, all actual positive inverse frames. The ordered
Leibniz tag sum is exactly the angular main term at each pair;
each kernel is smooth and compact in the angular and pair variables. -/
theorem actualShell_cell_kernel_identity {N j : ℕ}
    (p : ℝ×ℝ×E×E) (D : E×E→ℝ)
    (Ψ : ℝ×(E×E)→ℝ) (Φ : E×E→ℝ)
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
    (ha₂ : ∀ i v, ContDiff ℝ ∞ (fun θ => shellCellAngularMask e T a₂ i (v,θ))) :
    ∃ F : ShellWordTag S j→V→ShellPairSpace E→ℂ,
      (∀ i, ContDiff ℝ ∞ (Function.uncurry (F i))) ∧
      (∀ i, ∃ K : Set (V×ShellPairSpace E), IsCompact K ∧ ∀ z∉K, F i z.1 z.2=0) ∧
      let axis := fun k => stdOrthonormalBasis ℝ V k
      ∀ u∈B, ∀ v∈B, ∀ {W r : ℝ}, 0<W →
      shellCellMain p D Ψ e T A S g a₁ a₂ j r (u,v) =
        ∫ θ in closedBall (0:V) M, ∑ i : ShellWordTag S j,
          let spl := (endpointWordSplits i.2.2.1.1.toList)[i.2.2.2]
          (((((r*(p.1*p.2.1))⁻¹)^i.2.1.1*W^i.2.2.1.1.length:ℝ):ℂ)) *
          F i θ (shellEmbedLeft u+shellEmbedRight v) *
          shellSignedEndpointMask axis spl.1 (shellCellAngularMask e T a₁ i.1) (shellCellPhase₁ p Φ e T i.1) W ((r,θ),u) *
          star (shellSignedEndpointMask axis spl.2 (shellCellAngularMask e T a₂ i.1) (shellCellPhase₂ p Φ e T i.1) W ((r,θ),v)) := by
  classical
  have H (i : Fin N) := actualShell_frame_kernel hJ hsep (hU i) (h i) (hh i) (hpos i)
    (χ i) (hχ i) (A i) (hA i) (hAout i) (S i) (g i) (hg i) Ψ (e i) (T i) M (hAcut i)
  choose F hF hFc hFcon hFe using H
  let L (i : ShellWordTag S j) : V×ShellPairSpace E → ShellAngularParameter E V×ShellPairSpace E :=
    fun q => ((p,q.1),q.2)
  let F' (i : ShellWordTag S j) (θ : V) (z : ShellPairSpace E) := F i.1 i.2.1.1 i.2.2.1.1 (p,θ) z
  have hFs (i : ShellWordTag S j) : ContDiff ℝ ∞ (Function.uncurry (F' i)) :=
    (hF i.1 i.2.1.1 i.2.2.1.1).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hFcs (i : ShellWordTag S j) : ∃ K : Set (V×ShellPairSpace E), IsCompact K ∧ ∀ z∉K, F' i z.1 z.2=0 := by
    obtain ⟨K,hK,hzero⟩ := hFc i.1 i.2.1.1 i.2.2.1.1
    let K' := (fun z : ShellAngularParameter E V×ShellPairSpace E => (z.1.2,z.2)) '' K
    refine ⟨K',hK.image (continuous_fst.snd.prodMk continuous_snd),?_⟩
    intro q hq
    exact hzero ((p,q.1),q.2) (fun hz => hq ⟨((p,q.1),q.2),hz,rfl⟩)
  refine ⟨F',hFs,hFcs,?_⟩
  dsimp only
  intro u hu v hv W r hW
  let q := shellCellFrame p (u,v)
  let z0 := shellEmbedLeft u+shellEmbedRight v
  -- each tag is integrated against a compact angular volume, so the
  -- finite sum may pass under the integral.
  let σ := (volume : Measure V).restrict (closedBall (0:V) M)
  let K (i : Fin N) (t : ℕ) (w : ZoomInverseWord V) (spl : List (Fin (Module.finrank ℝ V))×List (Fin (Module.finrank ℝ V))) (θ : V) :=
    (((((r*(p.1*p.2.1))⁻¹)^t*W^w.length:ℝ):ℂ))*F i t w (p,θ) z0 *
    (normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) spl.1 (fun u' => a₁ (u,gnomonicChart (e i) (T i) u')) W θ*
      shellCellPhase₁ p Φ e T i ((r,θ),u)) *
    star (normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) spl.2 (fun v' => a₂ (v,gnomonicChart (e i) (T i) v')) W θ*
      shellCellPhase₂ p Φ e T i ((r,θ),v))
  have he (i : Fin N) (t : ℕ) :
      (((r*D (u,v))⁻¹:ℝ):ℂ)^t * zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) q
        (fun w => a₁ (u,w)*star (a₂ (v,w))) (r*(q.1*q.2.2.1)) t =
      ∫ θ, ∑ w∈S i t, ((endpointWordSplits w.toList).map (fun spl => K i t w spl θ)).sum ∂σ := by
    have H := hFe i p u v (hB u hu v hv) (D (u,v)) r W hW (hD i u hu v hv)
      (fun w => a₁ (u,w)) (fun w => star (a₂ (v,w))) (ha₁ i u)
      ((Complex.conjCLE : ℂ→L[ℝ] ℂ).contDiff.comp (ha₂ i v))
      (fun θ => shellCellPhase₁ p Φ e T i ((r,θ),u))
      (fun θ => star (shellCellPhase₂ p Φ e T i ((r,θ),v)))
      (fun θ hθ hactive => by
        unfold shellCellPhase₁ shellCellPhase₂
        dsimp only
        rw [star_star,realPhaseExp_freq_mul,←hphase i u hu v hv θ hθ hactive, realPhaseExp_sub_endpoints]) t
    rw [H]
    apply integral_congr_ae
    filter_upwards with θ
    apply Finset.sum_congr rfl
    intro w hw
    apply congrArg List.sum
    apply List.map_congr_left
    intro spl hspl
    unfold K
    have h₂ : ContDiff ℝ ∞ (fun θ => a₂ (v,gnomonicChart (e i) (T i) θ)) := ha₂ i v
    rw [normalizedEndpointWord_conj _ _ _ h₂,star_mul]
    ring
  change (∑ i : Fin N, ∑ t∈Finset.range j,
    (((r*D (u,v))⁻¹:ℝ):ℂ)^t * zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) q
      (fun w => a₁ (u,w)*star (a₂ (v,w))) (r*(q.1*q.2.2.1)) t) = _
  simp_rw [he]
  have hK (i : Fin N) (t : ℕ) (w : ZoomInverseWord V)
      (spl : List (Fin (Module.finrank ℝ V))×List (Fin (Module.finrank ℝ V))) :
      Continuous (K i t w spl) := by
    have hf : Continuous (fun θ => F i t w (p,θ) z0) :=
      (hF i t w).continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    have h1 : Continuous (fun θ => normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) spl.1
        (fun u' => a₁ (u,gnomonicChart (e i) (T i) u')) W θ) := by
      unfold normalizedEndpointWord
      exact (contDiff_directionalWord _ (fun _ => contDiff_const) _ _ (ha₁ i u)).continuous.div_const _
    have h2 : Continuous (fun θ => normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) spl.2
        (fun v' => a₂ (v,gnomonicChart (e i) (T i) v')) W θ) := by
      unfold normalizedEndpointWord
      exact (contDiff_directionalWord _ (fun _ => contDiff_const) _ _ (ha₂ i v)).continuous.div_const _
    exact ((continuous_const.mul hf).mul (h1.mul (hphase₁ i u hu r))).mul
      ((h2.mul (hphase₂ i v hv r)).star)
  have hKt (i : Fin N) (t : ℕ) : Continuous (fun θ =>
      ∑ w∈S i t, ((endpointWordSplits w.toList).map (fun spl => K i t w spl θ)).sum) :=
    continuous_finset_sum _ (fun w _ => continuous_list_sum _ (fun spl _ => hK i t w spl))
  have hInner (i : Fin N) :
      (∑ t∈Finset.range j, ∫ θ, ∑ w∈S i t, ((endpointWordSplits w.toList).map (fun spl => K i t w spl θ)).sum ∂σ) =
      ∫ θ, ∑ t∈Finset.range j, ∑ w∈S i t, ((endpointWordSplits w.toList).map (fun spl => K i t w spl θ)).sum ∂σ :=
    (integral_finset_sum _ (fun t _ => ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (hKt i t).continuousOn)).symm
  simp_rw [hInner]
  have hOuter : (∑ i : Fin N, ∫ θ, ∑ t∈Finset.range j, ∑ w∈S i t,
        ((endpointWordSplits w.toList).map (fun spl => K i t w spl θ)).sum ∂σ) =
      ∫ θ, ∑ i : Fin N, ∑ t∈Finset.range j, ∑ w∈S i t,
        ((endpointWordSplits w.toList).map (fun spl => K i t w spl θ)).sum ∂σ :=
    (integral_finset_sum _ (fun i _ => ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (continuous_finset_sum _ (fun t _ => hKt i t)).continuousOn)).symm
  rw [hOuter]
  apply integral_congr_ae
  filter_upwards with θ
  exact (shellWordTag_sum S (fun i t w spl => K i t w spl θ)).symm
end
end Falconer
