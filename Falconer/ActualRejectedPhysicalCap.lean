import Falconer.ActualRejectedSphereCap
import Falconer.ActualRejectedNormalizedSlope

open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Interval ComplexConjugate Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- The actual physical scalar phase now decays on the entire angular cap,
without an externally supplied smooth slope function, independent phase,
or integrability premise. The fixed-axis physical floor and genuine
slope jets are the outputs required of the center failure argument. -/
theorem actualRejected_physical_sphere_cap
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (q : E) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E) (hq : ‖q‖ = 1)
    (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
    (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
    (D : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
    (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
    (hD : ∀ v, ⟪u,D v⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + D y)
    {c : ℝ} (hc : 0 < c) (Q : ℕ → ℝ) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {δ r τ W sign : ℝ}, 0 < δ → δ ≤ 1 → r ≠ 0 → 0 < τ → 1 ≤ W →
    (sign = 1 ∨ sign = -1) →
    ∀ (e : ℝ) (x y : E) (β a b : E → ℂ),
    (∀ w : E, ‖w‖=1 → (e,(w,x)) ∈ U ∧ (e,(w,y)) ∈ U) →
    ContDiff ℝ ∞ β → ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    (∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
      gnomonicChart q T v = w) →
    (∀ z ∈ closedBall (0:RemoteAxisTail n) (δ/2),
      (∀ t ∈ Icc (-(δ/2)) (δ/2),
        c*τ ≤ sign*((rejectedChartSlope ψ (gnomonicChart q T) e x (L (t,z)) -
          rejectedChartSlope ψ (gnomonicChart q T) e y (L (t,z))) u)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j (deriv (fun t =>
          e*(ψ (e,(gnomonicChart q T (L (t,z)),x))-
             ψ (e,(gnomonicChart q T (L (t,z)),y))))) t‖ ≤ τ*(Q j*W^j)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i β (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i a (gnomonicChart q T (L (t,z)))‖ ≤ W^i ∧
        ‖iteratedFDeriv ℝ i b (gnomonicChart q T (L (t,z)))‖ ≤ W^i)) →
    ‖∫ w : sphere (0:E) 1,
      Complex.exp (((r:ℂ)*Complex.I)*((e*(ψ (e,((w:E),x))-ψ (e,((w:E),y))):ℝ):ℂ))*
        β w*a w*conj (b w) ∂(volume : Measure E).toSphere‖ ≤
      (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
        (δ*C*(W/(|r| * τ))^J) := by
  obtain ⟨C,hC,HC⟩ := actualRejected_cap_sphere_decay q T hq hT hd u hu D L hD hL hc Q hQ J
  refine ⟨C,hC,?_⟩
  intro δ r τ W sign hδ hδ1 hr hτ hW hs e x y β a b hdom hβ ha hb hS hAll
  let P (w : E) := sign*(e*(ψ (e,(w,x))-ψ (e,(w,y))))
  have hMap (p : E) : Continuous (fun v : RemoteAxisSpace n => (e,(gnomonicChart q T v,p))) :=
    continuous_const.prodMk ((gnomonicChart_contDiff q T).continuous.prodMk continuous_const)
  have hP : Continuous (fun v : RemoteAxisSpace n => P (gnomonicChart q T v)) := by
    exact continuous_const.mul (continuous_const.mul
      ((hψ.continuousOn.comp_continuous (hMap x)
          (fun v => (hdom _ (norm_gnomonicChart q T hq hT v)).1)).sub
        (hψ.continuousOn.comp_continuous (hMap y)
          (fun v => (hdom _ (norm_gnomonicChart q T hq hT v)).2))))
  have hex (z : RemoteAxisTail n) (hz : z ∈ closedBall (0:RemoteAxisTail n) (δ/2)) :
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), HasDerivAt (fun t => P (gnomonicChart q T (L (t,z)))) (τ*g t) t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), c ≤ g t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j g t‖ ≤ Q j*W^j) := by
    obtain ⟨hF,hJ,hA⟩ := hAll z hz
    obtain ⟨g,hg,hder,hpos,hjet⟩ := actualRejected_normalized_slice_extension hU hψ
      (gnomonicChart q T) (gnomonicChart_contDiff q T) e x y (D z) u
      hδ hτ (W := W) hs
      (fun t _ => hdom _ (norm_gnomonicChart q T hq hT _)) Q J
      (by simpa only [hL,add_comm] using hF) (by simpa only [hL,add_comm] using hJ)
    exact ⟨g,hg,fun t ht => by simpa only [P,hL,add_comm] using hder t ht,hpos,hjet⟩
  classical
  let g (z : RemoteAxisTail n) : ℝ → ℝ :=
    if hz : z ∈ closedBall (0:RemoteAxisTail n) (δ/2) then Classical.choose (hex z hz) else 0
  have hG (z : RemoteAxisTail n) (hz : z ∈ closedBall (0:RemoteAxisTail n) (δ/2)) :=
    Classical.choose_spec (hex z hz)
  have hsn : sign ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h := HC hδ hδ1 (mul_ne_zero hsn hr) hτ hW P β a b g hP hβ ha hb hS (by
    intro z hz
    have H := hG z hz
    simp only [g,dif_pos hz]
    exact ⟨H.1,fun t ht => H.2.1 t ⟨ht.1.le,ht.2.le⟩,H.2.2.1,H.2.2.2,(hAll z hz).2.2⟩)
  have hsignabs : |sign*r| = |r| := by rcases hs with rfl | rfl <;> simp
  rw [hsignabs] at h
  have hE (w : sphere (0:E) 1) :
    Complex.exp ((((sign*r:ℝ):ℂ)*Complex.I)*(P w:ℂ)) =
    Complex.exp (((r:ℂ)*Complex.I)*((e*(ψ (e,((w:E),x))-ψ (e,((w:E),y))):ℝ):ℂ)) := by
    congr 1
    exact remote_signed_phase_mul r _ sign hs
  simpa only [hE] using h
end
end Falconer
