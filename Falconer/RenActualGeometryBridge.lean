import Falconer.RenActualGeometry

/-! Convert the all-radius successful sample event into the counting
hypotheses of the separated point/tube geometry. The range r ≥ δ has
no upper cutoff: large radius tests are bounded by the total number
of original labels. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

theorem renSampleOccupancy_le_labels {X : Type*} {n : ℕ} (B : Set X) (x : Fin n → X) :
    renSampleOccupancy B x ≤ n := by
  classical
  rw [renSampleOccupancy_filter]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i ∈ B)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- The finite-sampler event controls every radius, not just those at
most 1 in its finite tests; constants absorb the dyadic up-rounding. -/
theorem renNetGood_all_radii (R : ℝ) (M N : ℕ) (tags : Finset (Fin 3))
    (b : Fin 3 → ℝ) {u C : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (x : Fin n → E)
    (hgood : x ∉ renNetBad R M N tags b (2*((renDepthRadius N)⁻¹)^(4*u)*n))
    (hC : ∀ tag ∈ tags, 2*2^(b tag) ≤ C)
    (hb : ∀ tag ∈ tags, 0 ≤ b tag)
    (tag : Fin 3) (htag : tag ∈ tags) (r : ℝ) (hr : renDepthRadius N ≤ r)
    (B : Set E) (hB : renRawTest R M tag r B) :
    (renSampleOccupancy B x : ℝ) ≤ C*(renDepthRadius N)^(-4*u)*(n:ℝ)*r^(b tag) := by
  let δ := renDepthRadius N
  have hδ : 0 < δ := renDepthRadius_pos N
  have hδ1 : δ ≤ 1 := by
    have h := renDepthRadius_anti (show 0 ≤ N by omega)
    simpa [δ,renDepthRadius] using h
  have hb0 := hb tag htag
  have hpow : (δ⁻¹)^(4*u) = δ^(-4*u) := by
    rw [show -4*u = -(4*u) by ring,Real.inv_rpow hδ.le,Real.rpow_neg hδ.le]
  have hC0 : 1 ≤ C := by
    have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb0
    linarith [hC tag htag]
  by_cases hr1 : r ≤ 1
  · have hh := renNetGood_test R M N tags b (2*(δ⁻¹)^(4*u)*n)
      x hgood tag htag r hr hr1 B hB
    rw [hpow] at hh
    calc
      _ ≤ _ := hh
      _ = (2*2^(b tag))*δ^(-4*u)*(n:ℝ)*r^(b tag) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC tag htag)
          (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg n)) (Real.rpow_nonneg (hδ.le.trans hr) _)
  · have hr' : 1 ≤ r := by linarith
    have hd : 1 ≤ δ^(-4*u) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
    have hbr : 1 ≤ r^(b tag) := Real.one_le_rpow hr' hb0
    calc
      _ ≤ (n:ℝ) := by exact_mod_cast renSampleOccupancy_le_labels B x
      _ = 1*1*(n:ℝ)*1 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul hC0 hd (by norm_num) (by linarith)) (Nat.cast_nonneg n))
        hbr (by norm_num) (by positivity)

/-- The actual ceiling sample sizes are bounded by twice δ^{-a}, and
the original bad-direction mass threshold Q^{-u} equals δ^u. -/
theorem renDepthRadius_sample_ceiling (N : ℕ) {a u : ℝ} (ha : 0 ≤ a) :
    (⌈((renDepthRadius N)⁻¹)^a⌉₊:ℝ) ≤ 2*(renDepthRadius N)^(-a) ∧
    ((renDepthRadius N)⁻¹)^(-u) = (renDepthRadius N)^u := by
  let δ := renDepthRadius N
  have hδ : 0 < δ := renDepthRadius_pos N
  have hd : δ ≤ 1 := by
    have h := renDepthRadius_anti (show 0 ≤ N by omega)
    simpa [δ,renDepthRadius] using h
  have hQ := (one_le_inv₀ hδ).mpr hd
  have hh := (ren_ceil_bounds (Real.one_le_rpow hQ ha)).2
  have he : (δ⁻¹)^a = δ^(-a) := by rw [Real.inv_rpow hδ.le,Real.rpow_neg hδ.le]
  constructor
  · change (⌈(δ⁻¹)^a⌉₊:ℝ) ≤ 2*δ^(-a)
    simpa [he] using hh
  · rw [Real.inv_rpow hδ.le,Real.rpow_neg hδ.le,inv_inv]


/-- The successful actual finite geometric draw needs no additional
occupancy premise: all inequalities are extracted from its tagged bad
event complement. This is the exact numerical interface of the remaining
deep Ren theorem. -/
theorem ren_actual_geometry_of_net_draw
    (α : Measure E) (G : Finset E) (m M N : ℕ) (width R A : ℝ)
    {u t q κ C : ℝ} (hu : 0 ≤ u) (hC : 0 < C)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hCq : 2*2^q ≤ C) (hCκ : 2*2^κ ≤ C) (hCt : 2*2^t ≤ C)
    (l : Fin ⌈((renDepthRadius N)⁻¹)^q⌉₊ → E)
    (x : Fin ⌈((renDepthRadius N)⁻¹)^t⌉₊ → E)
    (hl : ∀ i, l i ∈ renBadDirections α G m width
      (ENNReal.ofReal ((renDepthRadius N)^u)) ∩ sphere (0:E) 1)
    (hx : ∀ i, x i ∈ renRichRegion
      (renBadSelectedRelation α G m width (ENNReal.ofReal ((renDepthRadius N)^u)))
      l ((renDepthRadius N)^u) ∩ closedBall (0:E) R)
    (hG : ∀ a ∈ G, ‖a‖ ≤ A)
    (hgoodL : l ∉ renNetBad R M N ({1,2} : Finset (Fin 3))
      (fun tag => if tag = 1 then q else κ)
      (2*((renDepthRadius N)⁻¹)^(4*u)*⌈((renDepthRadius N)⁻¹)^q⌉₊))
    (hgoodX : x ∉ renNetBad R M N ({0} : Finset (Fin 3)) (fun _ => t)
      (2*((renDepthRadius N)⁻¹)^(4*u)*⌈((renDepthRadius N)⁻¹)^t⌉₊)) :
    let δ := renDepthRadius N
    let n := ⌈(δ⁻¹)^q⌉₊
    let p := ⌈(δ⁻¹)^t⌉₊
    ∃ (P : Finset E) (T : Finset (E × E)) (F : E → Finset (E × E)),
      (∀ z ∈ P, ∃ i, x i = z) ∧
      (∀ z ∈ P, ∀ w ∈ P, z ≠ w → δ < dist z w) ∧
      (p:ℝ) ≤ P.card * (2*C*δ^(-4*u)) ∧
      (∀ v ∈ closedBall (0:E) R, ∀ r ≥ δ,
        (((P.filter (fun z => z ∈ closedBall v r)).card : ℝ)) ≤
          (2*C)^2*δ^(-8*u)*P.card*r^t) ∧
      (∀ z ∈ T, ‖z.1‖ = 1 ∧ ⟪z.2,z.1⟫ = 0) ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → (δ < dist z.1 w.1 ∧ δ < dist z.1 (-w.1)) ∨
        (z.1 = w.1 ∧ δ < dist z.2 w.2)) ∧
      T.card ≤ n*m ∧
      (∀ z ∈ P, ∀ w ∈ F z, w ∈ T ∧ z ∈ renAnchorTube w.1 w.2
        (width+2*(R+A)*δ+2*δ)) ∧
      (∀ z ∈ P, (n:ℝ)*δ^(5*u)/(16*C) ≤ (F z).card) ∧
      (∀ z ∈ P, ∀ v ∈ sphere (0:E) 1, ∀ r ≥ δ,
        (((F z).filter (fun w => dist w.1 v ≤ r)).card : ℝ) ≤
          (32*C^2*2^q)*δ^(-9*u)*r^q*(F z).card) ∧
      (∀ z ∈ P, ∀ W : Submodule ℝ E, Module.finrank ℝ W = M → ∀ r ≥ δ,
        (((F z).filter (fun w => ‖w.1-renProjection W w.1‖ ≤ r)).card : ℝ) ≤
          (16*C^2*3^κ)*δ^(-9*u)*r^κ*(F z).card)
 := by
  dsimp only
  have hd := renDepthRadius_pos N
  have hn : 0 < ⌈((renDepthRadius N)⁻¹)^q⌉₊ := by
    have hh := Nat.le_ceil (((renDepthRadius N)⁻¹)^q)
    exact_mod_cast (show (0:ℝ) < (⌈((renDepthRadius N)⁻¹)^q⌉₊:ℕ) from
      (Real.rpow_pos_of_pos (inv_pos.mpr hd) _).trans_le hh)
  refine ren_actual_geometry_of_draw hn α G m M width R A hd hC ht hq hκ
    (renDepthRadius_sample_ceiling N (u:=u) hq).1
    (renDepthRadius_sample_ceiling N (u:=u) ht).1 l x
    (fun i => (hl i).1) (fun i => (hl i).2) (fun i => ⟨(hx i).2,(hx i).1⟩)
    hG ?_ ?_ ?_
  · intro v hv r hr
    have hh := renNetGood_all_radii R M N ({0} : Finset (Fin 3)) (fun _ => t)
      hu x hgoodX (fun _ _ => hCt) (fun _ _ => ht) 0 (by simp) r hr
      (closedBall v r) (by simp only [renRawTest,if_pos rfl]; exact ⟨v,hv,rfl⟩)
    exact hh
  · intro v hv r hr
    have hCb (tag : Fin 3) (hTag : tag ∈ ({1,2} : Finset (Fin 3))) :
        2*2^(if tag=1 then q else κ) ≤ C := by
      by_cases h : tag = 1 <;> simp [h,hCq,hCκ]
    have hb (tag : Fin 3) (_ : tag ∈ ({1,2} : Finset (Fin 3))) :
        0 ≤ (if tag=1 then q else κ) := by
      by_cases h : tag = 1 <;> simp [h,hq,hκ]
    have hh := renNetGood_all_radii R M N ({1,2} : Finset (Fin 3))
      (fun tag => if tag=1 then q else κ) hu l hgoodL hCb hb 1 (by simp) r hr
      (sphere (0:E) 1 ∩ closedBall v r)
      (by simp only [renRawTest,if_neg (show (1:Fin 3) ≠ 0 by decide),if_pos rfl]; exact ⟨v,hv,rfl⟩)
    simpa using hh
  · intro W hW r hr
    have hCb (tag : Fin 3) (hTag : tag ∈ ({1,2} : Finset (Fin 3))) :
        2*2^(if tag=1 then q else κ) ≤ C := by
      by_cases h : tag = 1 <;> simp [h,hCq,hCκ]
    have hb (tag : Fin 3) (_ : tag ∈ ({1,2} : Finset (Fin 3))) :
        0 ≤ (if tag=1 then q else κ) := by
      by_cases h : tag = 1 <;> simp [h,hq,hκ]
    have hh := renNetGood_all_radii R M N ({1,2} : Finset (Fin 3))
      (fun tag => if tag=1 then q else κ) hu l hgoodL hCb hb 2 (by simp) r hr
      (sphere (0:E) 1 ∩ {y | ‖y-renProjection W y‖ ≤ r})
      (by simp only [renRawTest,if_neg (show (2:Fin 3) ≠ 0 by decide),
        if_neg (show (2:Fin 3) ≠ 1 by decide)]; exact ⟨renProjection W,⟨W,hW,rfl⟩,rfl⟩)
    simpa [show (2:Fin 3) ≠ 1 by decide] using hh

end
end Falconer
