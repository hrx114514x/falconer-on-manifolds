import Falconer.RenLiProjectionObstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Set Metric Finset MeasureTheory Filter
open scoped Pointwise BigOperators Topology
namespace Falconer
noncomputable section
open Classical

/-- The real (one-dimensional) interval-coefficient projection growth
step of Li, Lemma 2.19. The discrete-ring generation (He Proposition 2.4)
is not part of this independent argument. -/
theorem renLi_interval_projection_growth {κ σ : ℝ} (hκ : 0<κ) (hσ : 0<σ) :
    ∃ ε>0, ∃ δ₀>0, ∀ δ, 0<δ → δ≤δ₀ →
    ∀ X:Finset ℝ,
    (∀ ρ≥δ,δ^ε*ρ^(-κ) ≤ (renBSGBallNum ρ (X:Set ℝ):ℝ)) →
    (renBSGBallNum δ (X:Set ℝ):ℝ)≤δ^(-(1-σ)-ε) →
    ∃ a∈Icc (1/2:ℝ) (3/2),
        δ^(-ε)*(renBSGBallNum δ (X:Set ℝ):ℝ) <
         (renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ)):ℝ) := by
  let t := min (σ/2) (1/2)
  have ht : 0<t := lt_min (by linarith) (by norm_num)
  have htσ : t ≤ σ/2 := min_le_left _ _
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let ε := min ((σ-t)/4) (t*κ/6)
  have he : 0<ε := lt_min (by linarith) (by positivity)
  have he1 : ε ≤ (σ-t)/4 := min_le_left _ _
  have he2 : ε ≤ t*κ/6 := min_le_right _ _
  have hp : 0<σ-2*ε-t := by linarith
  have hq : 0<t*κ-3*ε := by linarith [mul_pos ht hκ]
  have Hcont : ContinuousAt (fun δ:ℝ=>4*δ^(σ-2*ε-t)+16*(4:ℝ)^κ*δ^(t*κ-3*ε)) 0 :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le))).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr hq.le)))
  have Hlim : Tendsto (fun δ:ℝ=>4*δ^(σ-2*ε-t)+16*(4:ℝ)^κ*δ^(t*κ-3*ε)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne',Real.zero_rpow hq.ne'] using Hcont.tendsto
  have Hev := Hlim (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨r,hr,hrball⟩ := Metric.eventually_nhds_iff.mp Hev
  refine ⟨ε,he,min (r/2) 1,lt_min (by positivity) (by norm_num),?_⟩
  intro δ hδ hδ₀ X hlower hupper
  have hδ1 : δ≤1 := hδ₀.trans (min_le_right _ _)
  have hδr : δ<r := by linarith [hδ₀.trans (min_le_left (r/2) 1)]
  have Hlt : 4*δ^(σ-2*ε-t)+16*(4:ℝ)^κ*δ^(t*κ-3*ε)<1 := by
    exact hrball (by simpa [Real.dist_eq,abs_of_pos hδ] using hδr)
  let ρ := δ^t
  let N : ℝ := renBSGBallNum δ (X:Set ℝ)
  let C : ℝ := renBSGBallNum (2*ρ+2*δ) (X:Set ℝ)
  let K := δ^(-ε)
  have hρ : 0<ρ := Real.rpow_pos_of_pos hδ _
  have hK : 0<K := Real.rpow_pos_of_pos hδ _
  have hδρ : δ≤ρ := by
    calc
      δ = δ^(1:ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ^t := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ht1
  have hN : 0<N := (mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _)).trans_le (hlower δ le_rfl)
  have hcδ : δ ≤ 2*ρ+2*δ := by linarith
  have hC : 0<C := (mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos (lt_of_lt_of_le hδ hcδ) _)).trans_le (hlower _ hcδ)
  by_contra hn
  have hsmall (a : ℝ) (ha : a∈Icc (1/2:ℝ) (3/2)) : (renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ)):ℝ) ≤ K*N := by
    by_contra! hh
    exact hn ⟨a,ha,hh⟩
  have H := renLi_projection_obstruction X hδ hρ hK hN hC hsmall
  change 1≤4*K*N*δ/ρ+16*K^2/C at H
  have H1 : 4*K*N*δ/ρ ≤ 4*δ^(σ-2*ε-t) := by
    calc
      _ ≤ 4*K*δ^(-(1-σ)-ε)*δ/ρ := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hupper (by positivity)) hδ.le) hρ.le
      _ = _ := by
        unfold K ρ
        conv_rhs => rw [show σ-2*ε-t = (-ε+ (-(1-σ)-ε))+1-t by ring,
          Real.rpow_sub hδ,Real.rpow_add hδ,Real.rpow_add hδ,Real.rpow_one]
        ring
  have Hc : δ^ε*(4*ρ)^(-κ) ≤ C := by
    have hmono := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hδ hcδ)
      (show 2*ρ+2*δ ≤ 4*ρ by linarith) (show -κ≤0 by linarith)
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (hlower _ hcδ)
  have H2 : 16*K^2/C ≤ 16*(4:ℝ)^κ*δ^(t*κ-3*ε) := by
    have hlow : 0<δ^ε*(4*ρ)^(-κ) := by positivity
    calc
      _ ≤ 16*K^2/(δ^ε*(4*ρ)^(-κ)) := div_le_div_of_nonneg_left (by positivity) hlow Hc
      _ = _ := by
        unfold K ρ
        rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) (Real.rpow_nonneg hδ.le _),
          ←Real.rpow_mul hδ.le,Real.rpow_neg (by norm_num : 0≤(4:ℝ)),
          show t*κ-3*ε=(-ε)+(-ε)- (ε+t*(-κ)) by ring,
          Real.rpow_sub hδ, Real.rpow_add hδ, Real.rpow_add hδ]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hδ _),ne_of_gt (Real.rpow_pos_of_pos (by norm_num : 0<(4:ℝ)) κ)]
        ring
  linarith

end
end Falconer
