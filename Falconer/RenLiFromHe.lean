import Falconer.RenLiFatInterval
import Falconer.RenLiIntervalProjectionGrowth
import Falconer.RenScalarLiGrowthHook

namespace Falconer
noncomputable section
open Set Finset Metric Filter
open scoped BigOperators Pointwise Topology
open Classical

/-- Independent remaining real He fat-interval statement: specialization
of Li Proposition 2.4, with bounded stages of genuine ring operations.
No theorem below proves this deep hypothesis. -/
def renRealHeFatInterval (κ : ℝ) : Prop :=
  ∃ r₀:ℝ, 0<r₀ ∧ r₀<1 ∧ ∀ θ:ℝ, 0<θ → ∃ e:ℝ, 0<e ∧ ∃ j:ℕ, ∃ δ₀:ℝ, 0<δ₀ ∧
    ∀ δ, 0<δ → δ≤δ₀ → ∀ A:Finset ℝ, A.Nonempty →
    (∀ a∈A,|a-1|<r₀) →
    (∀ ρ≥δ,δ^e*ρ^(-κ)≤(renBSGBallNum ρ (A:Set ℝ):ℝ)) →
    ∀ w:ℝ, |w|≤δ^θ → ∃ a∈renScalarGenerated (A:Set ℝ) j, |w-a|≤δ

/-- A positive power absorbs a fixed constant uniformly at small δ. -/
theorem renLi_small_const_power {η : ℝ} (hη : 0<η) (C : ℝ) :
    ∃ d>0, ∀ δ, 0<δ → δ≤d → C≤δ^(-η) := by
  have hc : ContinuousAt (fun δ:ℝ=>C*δ^η) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 η (Or.inr hη.le))
  have H : Tendsto (fun δ:ℝ=>C*δ^η) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hη.ne'] using hc.tendsto
  have Hev := H (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp Hev
  refine ⟨r/2,by positivity,?_⟩
  intro δ hδ hd
  have hlt : C*δ^η<1 := hb (by rw [Real.dist_eq,sub_zero,abs_of_pos hδ]; linarith)
  rw [Real.rpow_neg hδ.le,←one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ η)).mpr hlt.le

/-- Real Li Theorem 1.4 now follows from the single precise real He
fat-interval input. Exact interval-coefficient projection growth has
already been derived by actual averaging and original covering
energies. All growth/perturbation/inversion losses are paid explicitly. -/
theorem renRealLiSumProduct_of_He {κ σ : ℝ} (hκ : 0<κ) (hσ : 0<σ)
    (hHe : renRealHeFatInterval κ) : renRealLiSumProduct κ σ := by
  classical
  obtain ⟨ep,hep,dp,hdp,hproj⟩ := renLi_interval_projection_growth hκ hσ
  let p := ep/40
  let θ := p/2
  have hp : 0<p := by dsimp [p]; positivity
  have hθ : 0<θ := by dsimp [θ]; positivity
  obtain ⟨r,hr,hr1,H⟩ := hHe
  obtain ⟨eh,heh,j,dh,hdh,hfat⟩ := H θ hθ
  let D : ℝ := (9:ℕ)^j
  have hD : 0<D := by dsimp [D]; positivity
  let e := min (min ep eh) (p/(6*D))
  have he : 0<e := lt_min (lt_min hep heh) (by positivity)
  have he₁ : e≤ep := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : e≤eh := (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : e≤p/(6*D) := min_le_right _ _
  have heD : 6*D*e≤p := by
    have HH := (le_div_iff₀ (show 0<6*D by positivity)).mp he₃
    linarith
  let F := renScalarIterFactor 1 j
  have hη₁ : 0<p-3*D*e := by linarith [mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) hD) he]
  have hη₂ : 0<p-θ := by dsimp [θ]; linarith
  have hη₃ : 0<ep-18*p := by dsimp [p]; linarith
  obtain ⟨d₁,hd₁,b₁⟩ := renLi_small_const_power hη₁ (26*F^3)
  obtain ⟨d₂,hd₂,b₂⟩ := renLi_small_const_power hη₂ 2
  obtain ⟨d₃,hd₃,b₃⟩ := renLi_small_const_power hη₃ (renScalarFactor 1*26^9)
  obtain ⟨d₄,hd₄,b₄⟩ := renLi_small_const_power he 2
  let d := min (min dp dh) (min (min d₁ d₂) (min (min d₃ d₄) 1))
  have hd : 0<d := lt_min (lt_min hdp hdh) (lt_min (lt_min hd₁ hd₂) (lt_min (lt_min hd₃ hd₄) (by norm_num)))
  refine ⟨r,hr,hr1,e,he,d,hd,?_⟩
  intro δ hδ hδd A X hAn hXn hAr hXr hAc hXc hupper
  have hδp : δ≤dp := (hδd.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδh : δ≤dh := (hδd.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₁ : δ≤d₁ := ((hδd.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ₂ : δ≤d₂ := ((hδd.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₃ : δ≤d₃ := (((hδd.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ₄ : δ≤d₄ := (((hδd.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ1 : δ≤1 := ((hδd.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  let K := δ^(-e)
  let G := renScalarIterBudget 1 K j
  let B := δ^(-p)
  let L := δ^θ
  have hK2 : 2≤K := b₄ δ hδ hδ₄
  have hK : 1≤K := (by norm_num : (1:ℝ)≤2).trans hK2
  have hKG_aux (n : ℕ) : K≤renScalarIterBudget 1 K n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (renScalarIterBudget_step_ge hK n)
  have hKG : K≤G := hKG_aux j
  have hGform : G=F*δ^(-e*D) := by
    unfold G K F D
    rw [renScalarIterBudget_formula,←Real.rpow_mul_natCast hδ.le]
    norm_num
  have hBG : 26*G^3≤B := by
    rw [hGform,mul_pow,←Real.rpow_mul_natCast hδ.le]
    have h := mul_le_mul_of_nonneg_right (b₁ δ hδ hδ₁) (Real.rpow_nonneg hδ.le (-e*D*3))
    rw [←Real.rpow_add hδ] at h
    convert h using 1
    · ring
    · unfold B
      congr 1
      ring
  have hBL : 2/L≤B := by
    have h := mul_le_mul_of_nonneg_right (b₂ δ hδ hδ₂) (Real.rpow_nonneg hδ.le (-θ))
    rw [←Real.rpow_add hδ] at h
    unfold L B
    rw [show 2/δ^θ=2*δ^(-θ) by rw [Real.rpow_neg hδ.le]; ring]
    convert h using 1
    congr 1
    ring
  have hfinal : renScalarNext 1 (26*B^2)≤δ^(-ep) := by
    change renScalarFactor 1*(26*(δ^(-p))^2)^9≤δ^(-ep)
    rw [mul_pow,←pow_mul,←Real.rpow_mul_natCast hδ.le]
    have h := mul_le_mul_of_nonneg_right (b₃ δ hδ hδ₃) (Real.rpow_nonneg hδ.le (-p*18))
    rw [←Real.rpow_add hδ] at h
    convert h using 1
    · ring
    · congr 1
      ring
  have hL : 0<L := Real.rpow_pos_of_pos hδ _
  have hfat' : ∀ w:ℝ, |w|≤L → ∃ a∈renScalarGenerated (A:Set ℝ) j, |w-a|≤δ := by
    apply hfat δ hδ hδh A hAn hAr
    intro ρ hρ
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he₂)
      (Real.rpow_nonneg (hδ.le.trans hρ) _)).trans (hAc ρ hρ)
  have hXc' (ρ:ℝ) (hρ:ρ≥δ) : δ^ep*ρ^(-κ)≤(renBSGBallNum ρ (X:Set ℝ):ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he₁)
      (Real.rpow_nonneg (hδ.le.trans hρ) _)).trans (hXc ρ hρ)
  have hupper' : (renBSGBallNum δ (X:Set ℝ):ℝ)≤δ^(-(1-σ)-ep) :=
    hupper.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  apply Classical.byContradiction
  intro hn
  have hs (a:ℝ) (ha:a∈A) : K*(renBSGBallNum δ (X:Set ℝ):ℝ) >
      (renBSGBallNum δ ((X:Set ℝ)+(X:Set ℝ)):ℝ)+
      renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ)) := by
    exact lt_of_not_ge (fun H=>hn ⟨a,ha,H⟩)
  have h1 : renScalarRealGood δ (X:Set ℝ) K 1 := by
    obtain ⟨a,ha⟩ := hAn
    have H := hs a ha
    have hn : (0:ℝ)≤renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ)) := by positivity
    refine ⟨by simpa using hK,?_⟩
    rw [one_smul]
    linarith
  have hS : ∀ a∈(A:Set ℝ),renScalarRealGood δ (X:Set ℝ) K a := by
    intro a ha
    have H := hs a ha
    have hp' : (0:ℝ)≤renBSGBallNum δ ((X:Set ℝ)+(X:Set ℝ)) := by positivity
    refine ⟨?_,by linarith⟩
    have hr' := hAr a ha
    have hab : |a|≤|a-1|+1 := by
      have H := abs_add_le (a-1) (1:ℝ)
      simpa using H
    linarith
  have hGood := renLi_good_from_fat_interval (A:Set ℝ) (X:Set ℝ) j hδ hδ1 hK hL
    (by exact_mod_cast hXn) hXr h1 hS (le_refl G) hKG hBG hBL hfat'
  obtain ⟨a,ha,hgrowth⟩ := hproj δ hδ hδp X hXc' hupper'
  have hab : |a|≤2 := by
    rw [abs_of_nonneg (by linarith [ha.1])]
    linarith [ha.2]
  have H := (hGood a hab).2.trans
    (mul_le_mul_of_nonneg_right hfinal (by positivity))
  exact (not_lt_of_ge H) hgrowth

end
end Falconer
