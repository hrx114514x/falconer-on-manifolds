import Falconer.RenWeakCVGridGroup

namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 40000
variable {n l R h : ℕ} {ι : Type*}

theorem renWeakCV_chart_grid_real
    (P : Finset (RenKakeyaSpace (n+2+l))) (T U : Fin (n+2) → Finset ι)
    (a v : ι → RenKakeyaSpace (n+2+l))
    (G : RenKakeyaSpace (n+2+l) →L[ℝ] (Fin (n+2+l) → ℝ))
    {C δ η W : ℝ} (hW : 1≤W) (hC : 0<C) (hδ : 0<δ) (hη : 0<η) (hR : 2≤R)
    (hRh : 1≤δ*(R:ℝ)^h) (hRh' : (R:ℝ)^h≤(R:ℝ)*δ⁻¹)
    (hstep : renGridStepFactor n (13^(n+1+l)) ≤ (R:ℝ≥0∞)^η)
    (hG : Function.Injective G)
    (hU : ∀ i, U i ⊆ T i)
    (hbound : ∀ p∈P, ‖G p‖≤C)
    (hs : ∀ i t, t∈U i → ∀ j ≠ Fin.castAdd l i, (R:ℝ)*|G (v t) j|≤|G (v t) (Fin.castAdd l i)|)
    (hhit : ∀ p∈P, ∀ i, ∃ t∈U i, ∃ τ : ℝ, ∀ j, |G p j-(G (a t) j+τ*G (v t) j)|≤2*C*W*δ)
    (hpack : ∀ Q : Finset (RenKakeyaSpace (n+2+l)), Q ⊆ P →
      ∀ z : Fin (n+2+l) → ℝ, ∀ w : ℝ, 0≤w →
      (∀ p∈Q, ∀ i, |G p i-z i|≤w) → (Q.card:ℝ)≤(2*(((n+2+l:ℕ):ℝ)*w)/δ+1)^(n+2+l)) :
    (P.card:ℝ) ≤
      (((4*((n+2+l:ℕ):ℝ)*C*W+1)^(n+2+l))+1)*
        ((R:ℝ)*δ⁻¹)^η * ∏ i, ((T i).card:ℝ)^(1/((n:ℝ)+1)) := by
  have hgrid := renWeakCV_chart_grid P T U a v G hW hC hδ hη hR hRh hstep hG hU hbound hs hhit hpack
  let A₀ : ℝ := ((4*((n+2+l:ℕ):ℝ)*C*W+1)^(n+2+l))+1
  let F : ℝ := ∏ i, ((T i).card:ℝ)^(1/((n:ℝ)+1))
  have hW0 : 0≤W := by linarith
  have hA₀ : 0≤A₀ := by dsimp [A₀]; positivity
  have hF : 0≤F := Finset.prod_nonneg fun _ _=>by positivity
  have hFe : (renGridWeight T).toReal = F := by
    unfold F renGridWeight
    rw [ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact (ENNReal.toReal_rpow ((T i).card:ℝ≥0∞) (1/((n:ℝ)+1))).symm.trans
      (congrArg (fun x : ℝ => x^(1/((n:ℝ)+1))) (ENNReal.toReal_natCast _))
  have hFtop : renGridWeight T ≠ ⊤ := by
    unfold renGridWeight
    apply ENNReal.prod_ne_top
    intro i _
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)
  have hRtop : ((R:ℝ≥0∞)^h)^η ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hη.le (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have htop : ENNReal.ofReal A₀*((R:ℝ≥0∞)^h)^η*renGridWeight T ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRtop) hFtop
  have hr := ENNReal.toReal_mono htop hgrid
  have hRe : (((R:ℝ≥0∞)^h)^η).toReal = ((R:ℝ)^h)^η := by
    rw [← ENNReal.toReal_rpow,ENNReal.toReal_pow,ENNReal.toReal_natCast]
  have hPe : ((P.card:ℝ≥0∞)).toReal=(P.card:ℝ) := ENNReal.toReal_natCast _
  have hK : (ENNReal.ofReal A₀).toReal = A₀ := ENNReal.toReal_ofReal hA₀
  change ((P.card:ℝ≥0∞)).toReal ≤ (ENNReal.ofReal A₀*((R:ℝ≥0∞)^h)^η*renGridWeight T).toReal at hr
  rw [hPe,ENNReal.toReal_mul,ENNReal.toReal_mul,hK,hRe,hFe] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity : 0≤(R:ℝ)^h) hRh' hη.le) hA₀) hF)

end
end Falconer
