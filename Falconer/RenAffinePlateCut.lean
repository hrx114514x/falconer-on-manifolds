import Falconer.RenAffinePlatePower
import Falconer.RenFurstExponent

/-! Actual affine-band avoidance in the retained high-degree P′ cut.
Absolute band counts (rather than normalized degree estimates) give
the sharp enough exponent, including the paid κ=1 logarithm. -/
namespace Falconer
noncomputable section
open Set Finset
variable {d : ℕ} {α β W : Type*} [DecidableEq α] [DecidableEq β]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def renPlateAbsoluteConstant (d H : ℕ) (A : ℝ) : ℝ :=
  4*renPlateCellConstant d H*(2*(H:ℝ)+3)*A*(1+2/Real.log 2)

theorem renPlate_dyadic_log (N : ℕ) :
    1+2*(N:ℝ) ≤ (1+2/Real.log 2)*(1+Real.log ((2:ℝ)^N)) := by
  rw [Real.log_pow]
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have he : (2/Real.log (2:ℝ))*((N:ℝ)*Real.log 2)=2*(N:ℝ) := by field_simp <;> ring
  have hnon : 0≤(N:ℝ)*Real.log 2 := by positivity
  have hnon' : 0≤2/Real.log (2:ℝ) := by positivity
  nlinarith

/-- Exact absolute affine-band charge on P′, keeping the incidence
relation unchanged and paying the full dyadic-log factor. -/
theorem renPlatePcut_absolute {r R δ : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N)
    (hδeq : δ=R⁻¹) (hrδ : δ≤r)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (hP : P.Nonempty) (hT : T.Nonempty)
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H : ℕ)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s| ≤ 1 ∧ ‖x p-(b t+s • v t)‖ ≤ (H:ℝ)*δ)
    (A ε κ : ℝ) (hA : 1≤A) (hε : 0≤ε) (hκ : 0≤κ) (hκ1 : κ≤1)
    (hRich : (T.card:ℝ)*R^(1-ε)≤renBushInc P T (fun p t => (p,t)∈E))
    (hPlate : ∀ w : ℝ, 0<w → w≤1 →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤
        A*δ^(-ε)*(T.card:ℝ)*w^κ) :
    ((renPlatePointBand (renBushPcut P T (fun p t => (p,t)∈E)) x L h r).card:ℝ)≤
      renPlateAbsoluteConstant d H A*(P.card:ℝ)*R^(2*ε)*(1+Real.log R)*r^κ := by
  classical
  have hR0 : 0<R := by rw [hRN]; positivity
  have hR1 : 1≤R := by rw [hRN]; exact one_le_pow₀ (by norm_num)
  have hδ : 0<δ := by rw [hδeq]; positivity
  have hr : 0<r := hδ.trans_le hrδ
  have hδN : δ=(2:ℝ)^(-(N:ℝ)) := by rw [hδeq,hRN,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  let J := renPlateCellConstant d H*(2*(H:ℝ)+3)*A*(T.card:ℝ)*
      δ^(-1-ε)*r^κ*(1+2*(N:ℝ))
  have hJ0 : 0≤J := by dsimp [J,renPlateCellConstant]; positivity
  have hJ := renPlate_affine_incidence_dyadic N δ hδN hrδ P T E x hinj b v h L hL hv H hInc
    A ε κ hA hε hκ hκ1 hPlate
  rw [renPlateBandEdges_bushInc] at hJ
  let I := renBushInc P T (fun p t => (p,t)∈E)
  have ht : 0<(T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hden : 0<(T.card:ℝ)*R^(1-ε) := by positivity
  have hI : 0<I := hden.trans_le hRich
  have hcut := renBushPcut_band_card_upper P T (fun p t => (p,t)∈E)
    (fun p => ‖L (x p-h)‖≤r) hP hI hJ
  change ((renPlatePointBand (renBushPcut P T (fun p t => (p,t)∈E)) x L h r).card:ℝ)
    ≤ 4*(P.card:ℝ)*J/I at hcut
  apply hcut.trans
  calc
    _ ≤ 4*(P.card:ℝ)*J/((T.card:ℝ)*R^(1-ε)) :=
      div_le_div_of_nonneg_left (by positivity) hden hRich
    _ = (4*renPlateCellConstant d H*(2*(H:ℝ)+3)*A)*(P.card:ℝ)*R^(2*ε)*(1+2*(N:ℝ))*r^κ := by
      have hpow : δ^(-1-ε)=R^(1+ε) := by
        rw [hδeq,← Real.rpow_neg_one R,← Real.rpow_mul hR0.le]
        congr 1
        ring
      have hp : R^(1+ε)/R^(1-ε)=R^(2*ε) := by
        rw [← Real.rpow_sub hR0]
        congr 1
        ring
      dsimp [J]
      rw [hpow, ← hp]
      field_simp [ht.ne', (Real.rpow_pos_of_pos hR0 (1-ε)).ne']
      ring
    _ ≤ _ := by
      unfold renPlateAbsoluteConstant
      have hlog : 1+2*(N:ℝ) ≤ (1+2/Real.log 2)*(1+Real.log R) := by
        rw [hRN]
        exact renPlate_dyadic_log N
      have hcoef : 0≤4*renPlateCellConstant d H*(2*(H:ℝ)+3)*A*(P.card:ℝ)*R^(2*ε) := by
        unfold renPlateCellConstant
        positivity
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hcoef)
        (Real.rpow_nonneg hr.le κ)
      convert hh using 1 <;> ring

/-- Actual selected-radius bound with A=9+4d: the exponent closure now
uses the derived absolute original-edge count, not assumed
nonconcentration of P′. -/
theorem renPlatePcut_selected {R δ : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N)
    (hδeq : δ=R⁻¹)
    (P : Finset α) (T : Finset β) (E : Finset (α × β))
    (hP : P.Nonempty) (hT : T.Nonempty)
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (hL : ‖L‖≤1)
    (hv : ∀ t∈T, ‖v t‖≤1) (H : ℕ)
    (hInc : ∀ t∈T, ∀ p∈P, (p,t)∈E → ∃ s : ℝ,
      |s|≤1 ∧ ‖x p-(b t+s • v t)‖≤(H:ℝ)*δ)
    (A ε κ s CP : ℝ) (hA : 1≤A) (hε : 0<ε) (hκ : 0<κ) (hκ1 : κ≤1) (hCP : 0≤CP)
    (hsmall : renFurstPlateChoice (2*(d:ℝ))*ε/κ ≤ 1)
    (hRich : (T.card:ℝ)*R^(1-ε)≤renBushInc P T (fun p t => (p,t)∈E))
    (hPlarge : (P.card:ℝ)≤CP*R^(s+1+ε))
    (hPlate : ∀ w : ℝ, 0<w → w≤1 →
      ((renPlateTubeBand T b v ((H:ℝ)*δ) L h w).card:ℝ)≤
        A*δ^(-ε)*(T.card:ℝ)*w^κ) :
    let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
    ((renPlatePointBand (renBushPcut P T (fun p t => (p,t)∈E)) x L h ρ).card:ℝ)≤
      (renPlateAbsoluteConstant d H A*CP*(1+ε⁻¹))*
        R^(s+1-(renFurstBushLoss (2*(d:ℝ))+1)*ε) := by
  have hR1 : 1≤R := by rw [hRN]; exact one_le_pow₀ (by norm_num)
  have hρδ : δ≤R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ) := by
    rw [hδeq,← Real.rpow_neg_one R]
    apply Real.rpow_le_rpow_of_exponent_le hR1
    linarith [show -(renFurstPlateChoice (2*(d:ℝ))*ε/κ) = -renFurstPlateChoice (2*(d:ℝ))*ε/κ by ring]
  have hC0 : 0≤renPlateAbsoluteConstant d H A := by
    unfold renPlateAbsoluteConstant renPlateCellConstant
    positivity
  exact renFurst_plate_small hR1 hκ hε hC0 hCP hPlarge
    (renPlatePcut_absolute N hRN hδeq hρδ P T E hP hT x hinj b v h L hL hv H hInc
      A ε κ hA hε.le hκ.le hκ1 hRich hPlate)

end
end Falconer
