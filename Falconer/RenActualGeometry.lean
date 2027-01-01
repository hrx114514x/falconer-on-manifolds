import Falconer.RenActualSignedCounts

/-! Complete finite conversion from actual two draws to separated
geometric point/tube sets with their local and relative counting bounds.
The numerical incidence contradiction remains conditional on the explicitly
stated deep Ren lower bound, not hidden in the sample or geometry. -/
namespace Falconer
noncomputable section
open Classical Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- Actual finite geometric data and exact counting budgets. The point
and angular laws may have different exponents t, q, κ. All coefficients
are retained explicitly for the subsequent strict scale-slack argument. -/
theorem ren_actual_geometry_of_draw {n p : ℕ} (hn : 0 < n)
    (α : Measure E) (G : Finset E) (m M : ℕ) (width R A : ℝ)
    {δ u t q κ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hn' : (n:ℝ) ≤ 2*δ^(-q)) (hp' : (p:ℝ) ≤ 2*δ^(-t))
    (l : Fin n → E) (x : Fin p → E)
    (hl : ∀ i, l i ∈ renBadDirections α G m width (ENNReal.ofReal (δ^u)))
    (hunit : ∀ i, l i ∈ sphere (0:E) 1)
    (hx : ∀ i, x i ∈ closedBall (0:E) R ∩ renRichRegion
        (renBadSelectedRelation α G m width (ENNReal.ofReal (δ^u))) l (δ^u))
    (hG : ∀ a ∈ G, ‖a‖ ≤ A)
    (hball : ∀ v ∈ closedBall (0:E) R, ∀ r ≥ δ,
      (renSampleOccupancy (closedBall v r) x : ℝ) ≤ C*δ^(-4*u)*(p:ℝ)*r^t)
    (hcap : ∀ v ∈ sphere (0:E) 1, ∀ r ≥ δ,
      (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v r) l : ℝ)
        ≤ C*δ^(-4*u)*(n:ℝ)*r^q)
    (hplane : ∀ W : Submodule ℝ E, Module.finrank ℝ W = M → ∀ r ≥ δ,
      (renSampleOccupancy (sphere (0:E) 1 ∩ {y | ‖y-renProjection W y‖ ≤ r}) l : ℝ)
        ≤ C*δ^(-4*u)*(n:ℝ)*r^κ) :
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
          (16*C^2*3^κ)*δ^(-9*u)*r^κ*(F z).card) := by
  classical
  obtain ⟨P,hP,hsep,hcov⟩ := ren_actual_separated_sample x hδ.le
  have hPball (z : E) (hz : z ∈ P) : z ∈ closedBall (0:E) R := by
    obtain ⟨i,rfl⟩ := hP z hz
    exact (hx i).1
  have hPrich (z : E) (hz : z ∈ P) : z ∈ renRichRegion
      (renBadSelectedRelation α G m width (ENNReal.ofReal (δ^u))) l (δ^u) := by
    obtain ⟨i,rfl⟩ := hP z hz
    exact (hx i).2
  have hpδ : (p:ℝ)*δ^t ≤ 2 := by
    calc
      _ ≤ 2*δ^(-t)*δ^t := mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hδ.le _)
      _ = 2 := by rw [mul_assoc,← Real.rpow_add hδ]; ring_nf; simp
  have hnδ : (n:ℝ)*δ^q ≤ 2 := by
    calc
      _ ≤ 2*δ^(-q)*δ^q := mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hδ.le _)
      _ = 2 := by rw [mul_assoc,← Real.rpow_add hδ]; ring_nf; simp
  have hcapSmallP (z : E) (hz : z ∈ P) :
      (renSampleOccupancy (closedBall z δ) x : ℝ) ≤ 2*C*δ^(-4*u) := by
    calc
      _ ≤ C*δ^(-4*u)*(p:ℝ)*δ^t := hball z (hPball z hz) δ le_rfl
      _ = C*δ^(-4*u)*((p:ℝ)*δ^t) := by ring
      _ ≤ C*δ^(-4*u)*2 := mul_le_mul_of_nonneg_left hpδ (by positivity)
      _ = _ := by ring
  have hPL := ren_actual_sample_lower x P δ (2*C*δ^(-4*u)) (by positivity) hcov hcapSmallP
  have hcapSmall (v : E) (hv : v ∈ sphere (0:E) 1) :
      (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v δ) l : ℝ) ≤ 2*C*δ^(-4*u) := by
    calc
      _ ≤ C*δ^(-4*u)*(n:ℝ)*δ^q := hcap v hv δ le_rfl
      _ = C*δ^(-4*u)*((n:ℝ)*δ^q) := by ring
      _ ≤ C*δ^(-4*u)*2 := mul_le_mul_of_nonneg_left hnδ (by positivity)
      _ = _ := by ring
  have hu' (i : Fin n) : ‖l i‖ = 1 := by simpa [mem_sphere,dist_zero_right] using hunit i
  obtain ⟨lists,inc,f,hlist,hTunit,hTsep,hInc,hchoose,hTcard⟩ := ren_actual_canonical_family
    hn α G m width R A hδ.le (Real.rpow_nonneg hδ.le _) l hl hu' hG P
    (fun z hz => by simpa [mem_closedBall,dist_zero_right] using hPball z hz) hPrich
  let T := Finset.univ.biUnion lists
  let F := fun z => (inc z).image (f z)
  have hFmem (z : E) (hz : z ∈ P) (w : E × E) (hw : w ∈ F z) :
      w ∈ T ∧ z ∈ renAnchorTube w.1 w.2 (width+2*(R+A)*δ+2*δ) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(hchoose z hz i hi).1⟩,
      (hchoose z hz i hi).2.2⟩
  have hFnear (z : E) (hz : z ∈ P) := fun i hi => (hchoose z hz i hi).2.1
  have hFL (z : E) (hz : z ∈ P) : (n:ℝ)*δ^(5*u)/(16*C) ≤ (F z).card := by
    have hFib := ren_actual_signed_fiber l (inc z) (f z) δ (2*C*δ^(-4*u)) hunit
      (fun i hi => by simpa [mem_sphere,dist_zero_right] using
        (hTunit (f z i) ((hFmem z hz _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)).1)).1)
      (hFnear z hz) hcapSmall
    have hh := ren_distinct_local_lower (inc z) (f z) (δ:=δ) (u:=u) (n:=(n:ℝ)/4)
      (C:=4*C) hδ (by positivity) (by positivity)
      (by simpa [mul_div_assoc,mul_comm,mul_left_comm] using hInc z hz)
      (fun w hw => (hFib w hw).trans_eq (by ring))
    calc
      _ = ((n:ℝ)/4)*δ^(5*u)/(4*C) := by ring
      _ ≤ _ := hh
  have hnorm (z : E) (hz : z ∈ P) : (n:ℝ) ≤ (F z).card * (16*C) / δ^(5*u) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr
    exact (div_le_iff₀ (by positivity : 0 < 16*C)).mp (hFL z hz)
  refine ⟨P,T,F,hP,hsep,hPL,?_,hTunit,hTsep,hTcard,hFmem,hFL,?_,?_⟩
  · intro v hv r hr
    refine ren_actual_sample_relative x P hP _ hδ (by positivity) (hδ.le.trans hr) hPL ?_
    refine (hball v hv r hr).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : C ≤ 2*C)
          (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg p))
      (Real.rpow_nonneg (hδ.le.trans hr) _)
  · intro z hz v hv r hr
    have hc1 : (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v (r+δ)) l : ℝ) ≤
        C*δ^(-4*u)*(n:ℝ)*(2*r)^q :=
      (hcap v hv _ (by linarith)).trans (by gcongr <;> linarith)
    have hc2 : (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall (-v) (r+δ)) l : ℝ) ≤
        C*δ^(-4*u)*(n:ℝ)*(2*r)^q :=
      (hcap (-v) (ren_neg_sphere _ hv) _ (by linarith)).trans (by gcongr <;> linarith)
    have hc := ren_actual_signed_cap_count l (inc z) (f z) v r δ hunit (hFnear z hz)
    have hreal : (((F z).filter (fun w => dist w.1 v ≤ r)).card : ℝ) ≤
        (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall v (r+δ)) l : ℝ) +
        (renSampleOccupancy (sphere (0:E) 1 ∩ closedBall (-v) (r+δ)) l : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ 2*C*δ^(-4*u)*(n:ℝ)*(2*r)^q := by linarith
      _ ≤ 2*C*δ^(-4*u)*((F z).card*(16*C)/δ^(5*u))*(2*r)^q := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnorm z hz) (by positivity))
          (Real.rpow_nonneg (by linarith : 0 ≤ 2*r) _)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hδ.le.trans hr),
        show -9*u = -4*u-5*u by ring,Real.rpow_sub hδ]; ring
  · intro z hz W hW r hr
    have hc := ren_actual_signed_plane_count l (inc z) (f z) W r δ hunit (hFnear z hz)
    have hreal : (((F z).filter (fun w => ‖w.1-renProjection W w.1‖ ≤ r)).card : ℝ) ≤
        (renSampleOccupancy (sphere (0:E) 1 ∩ {y | ‖y-renProjection W y‖ ≤ r+2*δ}) l : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ _ := hreal
      _ ≤ C*δ^(-4*u)*(n:ℝ)*(r+2*δ)^κ := hplane W hW _ (by linarith)
      _ ≤ C*δ^(-4*u)*(n:ℝ)*(3*r)^κ := by gcongr <;> linarith
      _ ≤ C*δ^(-4*u)*((F z).card*(16*C)/δ^(5*u))*(3*r)^κ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hnorm z hz) (by positivity))
          (Real.rpow_nonneg (by linarith : 0 ≤ 3*r) _)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (hδ.le.trans hr),
        show -9*u = -4*u-5*u by ring,Real.rpow_sub hδ]; ring

end
end Falconer
