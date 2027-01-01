import Falconer.ActualRejectedAxisJets
import Falconer.ActualGraphAngularPairShell

open Set MeasureTheory Metric Filter
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ}

/-- True ambient angular rejection of the actual phase, not a supplied
axis test. The axis and sign are chosen once at the fixed cell centers.
A finite orthonormal basis absorbs all possible fixed-axis constants
before the scales and cells are chosen. -/
theorem actualGraphAngularPair_center_failure {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (q : E) (hq : ‖q‖ = 1) (T : RemoteAxisSpace n →ₗᵢ[ℝ] E)
    (hT : ∀ v, ⟪q,T v⟫_ℝ = 0)
    (hTr : ∀ v : E, ⟪v,q⟫_ℝ = 0 → ∃ a : RemoteAxisSpace n, T a = v)
    (hd : Module.finrank ℝ E = Module.finrank ℝ (RemoteAxisSpace n)+1)
    (B : OrthonormalBasis ι ℝ (RemoteAxisSpace n))
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w : E, ‖w‖=1 → ∀ x∈S, (e,(w,x))∈U)
    (hinv : ∀ e p w z, (e,(p,z))∈U → (e,(w,z))∈U →
      radialNormalize p=radialNormalize w → ψ (e,(p,z))=ψ (e,(w,z)))
    (J : ℕ) :
    ∃ M ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ e∈I, ∀ x₀ y₀ : S, ∀ {τ s d δ W R : ℝ},
      0 < τ → 0 ≤ s → 0 ≤ d → 0 < δ → δ ≤ 1 → 1 ≤ W → 0 < R →
      τ < ‖e • retainedAngular ψ (e,(q,(x₀:E))) - e • retainedAngular ψ (e,(q,(y₀:E)))‖ →
      ‖e • (x₀:E)-e • (y₀:E)‖ ≤ d →
      M*(2*s+d*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∀ (β : E → ℂ) (b c : E → S → ℂ),
      ContDiff ℝ ∞ β →
      (∀ w : sphere (0:E) 1, β w ≠ 0 → ∃ v ∈ ball (0:RemoteAxisSpace n) (δ/3),
        gnomonicChart q T v = w) →
      ∀ x y : S, ‖e • (x:E)-e • (x₀:E)‖≤s → ‖e • (y:E)-e • (y₀:E)‖≤s →
      ‖e • (x:E)-e • (y:E)‖/τ ≤ W →
      ContDiff ℝ ∞ (fun a => b a x) → ContDiff ℝ ∞ (fun a => c a y) →
      (∀ v : RemoteAxisSpace n, ‖v‖ ≤ δ → ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i β (gnomonicChart q T v)‖≤W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => b a x) (gnomonicChart q T v)‖≤W^i ∧
        ‖iteratedFDeriv ℝ i (fun a => c a y) (gnomonicChart q T v)‖≤W^i) →
      ∀ t ∈ Ioc (1/4:ℝ) 4,
      ‖∫ w, actualGraphAngularPair ψ e R t (fun a => β a)
        (fun a => b a) (fun a => c a) x y w ∂(volume : Measure E).toSphere‖ ≤
        (volume : Measure (RemoteAxisTail n)).real (closedBall 0 (δ/2)) *
          (δ*C*(4*W/(R*τ))^J) := by
  classical
  obtain ⟨M,hM,Q,hQ,HM⟩ := actualRejected_ambient_axis_and_jets hU hψ q hq T hT hTr B hI hS hcI hcS hdom hinv
  have hu (i : ι) : ‖B i‖=1 := B.orthonormal.norm_eq_one i
  choose D L hD hL using fun i : ι => exists_remoteAxis_coordinates (B i) (hu i)
  let c : ℝ := (2*((Fintype.card ι:ℝ)+1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  choose C hC HC using fun i : ι => actualGraphAngularPair_shell_decay (S := S) hU hψ q T hq hT hd
    (B i) (hu i) (D i) (L i) (hD i) (hL i) hc Q hQ J
  refine ⟨M,hM,∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro e he x₀ y₀ τ s d δ W R hτ hs hd0 hδ hδ1 hW hR hfail hdiam hbudget
  obtain ⟨i,sign,hsign,H⟩ := HM e he x₀ x₀.property y₀ y₀.property τ hτ hfail
    s d δ W hs hd0 hδ hδ1 hW hdiam hbudget
  intro β b a hβ hβS x y hx hy hxy hb ha hj t ht
  have Hxy := H x x.property y y.property hx hy hxy
  have HAll : ∀ z ∈ closedBall (0:RemoteAxisTail n) (δ/2),
      (∀ t ∈ Icc (-(δ/2)) (δ/2),
        c*τ ≤ sign*((rejectedChartSlope ψ (gnomonicChart q T) e x ((L i) (t,z)) -
          rejectedChartSlope ψ (gnomonicChart q T) e y ((L i) (t,z))) (B i))) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j (deriv (fun t =>
          e*(ψ (e,(gnomonicChart q T ((L i) (t,z)),(x:E)))-
             ψ (e,(gnomonicChart q T ((L i) (t,z)),(y:E)))))) t‖ ≤ τ*(Q j*W^j)) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j β (gnomonicChart q T ((L i) (t,z)))‖ ≤ W^j ∧
        ‖iteratedFDeriv ℝ j (fun v => b v x) (gnomonicChart q T ((L i) (t,z)))‖ ≤ W^j ∧
        ‖iteratedFDeriv ℝ j (fun v => a v y) (gnomonicChart q T ((L i) (t,z)))‖ ≤ W^j) := by
    intro z hz
    have hz' : ‖D i z‖ ≤ δ/2 := by
      rw [(D i).norm_map]
      simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨?_,?_,?_⟩
    · intro t ht
      simpa only [hL i,add_comm,mul_comm c τ,c,div_eq_mul_inv] using (Hxy (D i z) hz' t ht).1
    · intro t ht j hj hjJ
      simpa only [hL i,add_comm] using (Hxy (D i z) hz' t ht).2 j hj
    · intro t ht j hjJ
      exact hj ((L i) (t,z)) ((remoteAxis_large_box (hu i) (hD i) (hL i) hδ z t
        (by simpa only [mem_closedBall,dist_zero_right] using hz) (abs_le.mpr ht)).le) j hjJ
  have h := HC i hδ hδ1 hR hτ hW hsign e x y β b a
      (fun w hw => ⟨hdom e he w hw x x.property,hdom e he w hw y y.property⟩) hβ hb ha hβS HAll t ht
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ (measureReal_nonneg)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ i)) hδ.le
end
end Falconer
