import Falconer.RenGraphRegularDualFromStrong
import Falconer.RenGraphHalfScaleSaturation

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Full improved actual regular half-scale dual lower bound, conditional
only on independent strong slicing. The original fine profile losses
are chosen four times smaller than the relative improvement, paying
the true rank-one degree floor. This is the regular case of Ren's
dual incidence theorem, not the remaining general multiscale induction. -/
theorem renGraph_regular_dual_gain_from_strong
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+1≤d)
    (B C q t κ β η : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hq : 0≤q) (hqt : q<t) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hη : 0<η) (hηq : 2*η≤q)
    (hStrong : ∃ Ns : ℕ,∀ n≥Ns,
      let δ := renDepthRadius n
      let Bmax := renRegularFixedBound d B C
      renGraphStrongAffineSliceAt b δ k (t-q) (renRegularFixedKappa k β) Bmax (4*Bmax+C+2) δ
        (δ^(-η)) (δ^(-3*η)) (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η))) :
    ∃ σ : ℝ,σ>0 ∧ ∃ N : ℕ,∀ n≥N,
      ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ),
      let δ := renDepthRadius (2*n)
      let Δ := renDepthRadius n
      let K := δ^(-σ)
      renGraphNiceGeometry b δ B C o P T F D →
      renGraphPointProfile b δ o P K t →
      ((P.image (RenGraphNetTube.coarsePoint o δ Δ)).card:ℝ)≤K*Δ^(-t) →
      renGraphPlateProfile b δ C P F D 1 K q →
      renGraphPlateProfile b δ C P F D (k+1) K κ →
      δ^(-2*q-σ)≤(T.card:ℝ) := by
  obtain ⟨ε,hε,Nr,hR⟩ := renGraph_regular_dual_relative_from_strong b k hk B C q t κ β η
    hB hC hq hqt ht hβ hβt hβκ hη hηq hStrong
  let A := max 1 (2*(d:ℝ)*(C+1))
  obtain ⟨Na,hNa⟩ := renDepthRadius_eventually_neg_ge (ε/4) (A^q) (by positivity)
  obtain ⟨Ng,hNg⟩ := renRegular_fixed_geometry_absorb d k B C β (ε/4) hB hC hβ.le (by positivity)
  let σ := ε/8
  refine ⟨σ,by positivity,max Nr (max Na Ng),?_⟩
  intro n hn o P T F D
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let K := δ^(-σ)
  have hδ : 0<δ := renDepthRadius_pos (2*n)
  have hΔ : 0<Δ := renDepthRadius_pos n
  have hΔ1 : Δ≤1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδe : δ=Δ^2 := by unfold δ Δ renDepthRadius; rw [Nat.mul_comm,pow_mul]
  have hScale (a : ℝ) : δ^a=Δ^(2*a) := by rw [hδe,←Real.rpow_natCast Δ 2,←Real.rpow_mul hΔ.le]; norm_num
  have hK : K=Δ^(-ε/4) := by unfold K σ; rw [hScale]; congr 1 <;> ring
  have hK1 : 1≤K := by
    rw [hK]
    simpa using Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (show -ε/4≤0 by linarith)
  have hKupper : K≤Δ^(-ε) := by rw [hK]; exact Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by linarith)
  intro hgeom hpoint hregular hplate hplateM
  have hRel := hR n ((le_max_left _ _).trans hn) o P T F D K K K K hK1 hK1 hK1 hK1
    hKupper hKupper hKupper hKupper hgeom hpoint hregular hplate hplateM
  have hsmall : A*δ≤1 := (hNg n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))).2.2.2.2.1
  have hA : A^q≤Δ^(-ε/4) := by
    rw [show -ε/4=-(ε/4) by ring]
    exact hNa n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hKA : K*A^q≤Δ^(-ε/2) := by
    calc
      _ ≤ Δ^(-ε/4)*Δ^(-ε/4) := mul_le_mul (le_of_eq hK) hA (Real.rpow_nonneg (by
        dsimp [A]; positivity) q) (Real.rpow_nonneg hΔ.le _)
      _ = _ := by rw [←Real.rpow_add hΔ]; congr 1 <;> ring
  have hA0 : 0<A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKA0 : 0<K*A^q := mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hA0 _)
  have hFloor := renGraph_degree_floor_normalized b hδ B C K q hC hK1 hq o P T F D hgeom hplate hsmall
  have hInv : Δ^(ε/2)≤(K*A^q)⁻¹ := by
    rw [show Δ^(ε/2)=(Δ^(-ε/2))⁻¹ by rw [show -ε/2=-(ε/2) by ring,Real.rpow_neg hΔ.le,inv_inv]]
    exact inv_le_inv₀ (Real.rpow_pos_of_pos hΔ _) hKA0 |>.mpr hKA
  have hD : Δ^(-2*q+ε/2)≤(D:ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hΔ (2*q))
    rw [←Real.rpow_add hΔ,show -2*q+ε/2+2*q=ε/2 by ring]
    rw [←hScale q]
    exact hInv.trans hFloor
  calc
    _ = Δ^(2*(-2*q-σ)) := hScale _
    _ ≤ Δ^(-4*q-ε/2) := Real.rpow_le_rpow_of_exponent_ge hΔ hΔ1 (by dsimp [σ]; linarith)
    _ = Δ^(-2*q+ε/2)*Δ^(-2*q-ε) := by rw [←Real.rpow_add hΔ]; congr 1 <;> ring
    _ ≤ (D:ℝ)*Δ^(-2*q-ε) := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hΔ.le _)
    _ ≤ _ := hRel.le

end
end Falconer
