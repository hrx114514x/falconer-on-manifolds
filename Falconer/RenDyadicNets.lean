import Falconer.RenPlaneNets
import Mathlib.Data.Finset.Prod

/-! Simultaneous finite tests at every dyadic radius between the mesh and
one. The fixed spatial, spherical and projection nets are chosen at the
finest mesh; larger tests use the very same representatives. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
set_option linter.unusedSectionVars false

def renDepthRadius (j : ℕ) : ℝ := (2:ℝ)⁻¹ ^ j

theorem renDepthRadius_pos (j : ℕ) : 0 < renDepthRadius j := by
  unfold renDepthRadius
  positivity

theorem renDepthRadius_succ (j : ℕ) : renDepthRadius j = 2*renDepthRadius (j+1) := by
  simp only [renDepthRadius,pow_succ]
  ring

theorem renDepthRadius_anti : Antitone renDepthRadius := by
  apply antitone_nat_of_succ_le
  intro j
  linarith [renDepthRadius_succ j,renDepthRadius_pos (j+1)]

theorem renDepthRadius_inv (j : ℕ) : (renDepthRadius j)⁻¹ = (2:ℝ)^j := by
  simp [renDepthRadius]

theorem renDepthRadius_round (N : ℕ) {r : ℝ} (hr : renDepthRadius N ≤ r) (hr' : r ≤ 1) :
    ∃ j ∈ Finset.range (N+1), r ≤ renDepthRadius j ∧ renDepthRadius j ≤ 2*r := by
  induction N with
  | zero =>
      have h : r = 1 := by simp [renDepthRadius] at hr; linarith
      subst r
      exact ⟨0,by simp,by norm_num [renDepthRadius],by norm_num [renDepthRadius]⟩
  | succ N ih =>
      by_cases h : renDepthRadius N ≤ r
      · obtain ⟨j,hj,h₁,h₂⟩ := ih h
        exact ⟨j,Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),h₁,h₂⟩
      · exact ⟨N,Finset.mem_range.mpr (by omega),(lt_of_not_ge h).le,by
          rw [renDepthRadius_succ N]
          linarith⟩

theorem renDepthRadius_card (N : ℕ) : (N+1:ℝ) ≤ (renDepthRadius N)⁻¹ := by
  rw [renDepthRadius_inv]
  induction N with
  | zero => norm_num
  | succ N ih =>
      push_cast
      rw [pow_succ]
      linarith [show (1:ℝ) ≤ 2^N from one_le_pow₀ (by norm_num)]

/-- The explicit simultaneous net cardinal bound is polynomial in δ⁻¹,
with a fixed exponent D=max{dim H,dim End H}+1. -/
theorem ren_simultaneous_polynomial_bound (n p : ℕ) {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 < d) (hd1 : d ≤ 1) :
    d⁻¹ * ((2*R/d+1)^n+(2/d+1)^n+(2/d+1)^p) ≤
      ((2*R+1)^n+3^n+3^p)*(d⁻¹)^(max n p+1) := by
  have hdi : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr hd1
  have h₁ : 2*R/d+1 ≤ (2*R+1)*d⁻¹ := by
    rw [div_eq_mul_inv,add_mul,one_mul]
    linarith
  have h₂ : 2/d+1 ≤ (3:ℝ)*d⁻¹ := by
    rw [div_eq_mul_inv]
    linarith
  have hn : (d⁻¹)^n ≤ (d⁻¹)^max n p := pow_le_pow_right₀ hdi (le_max_left _ _)
  have A : (2*R/d+1)^n ≤ (2*R+1)^n*(d⁻¹)^max n p := by
    calc
      _ ≤ ((2*R+1)*d⁻¹)^n := pow_le_pow_left₀ (by positivity) h₁ _
      _ = _ * (d⁻¹)^n := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  have B (k : ℕ) (hk : k ≤ max n p) :
      (2/d+1)^k ≤ 3^k*(d⁻¹)^max n p := by
    calc
      _ ≤ (3*d⁻¹)^k := pow_le_pow_left₀ (by positivity) h₂ _
      _ = _ * (d⁻¹)^k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hdi hk) (by positivity)
  calc
    _ ≤ d⁻¹*((2*R+1)^n*(d⁻¹)^max n p+3^n*(d⁻¹)^max n p+3^p*(d⁻¹)^max n p) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add A (B n (le_max_left _ _)))
        (B p (le_max_right _ _))) (by positivity)
    _ = _ := by rw [pow_succ]; ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (H →L[ℝ] H)] [BorelSpace (H →L[ℝ] H)]

def renBallTest (j : ℕ) (c : H) : Set H := closedBall c (2*renDepthRadius j)

def renCapTest (j : ℕ) (c : H) : Set H := sphere 0 1 ∩ renBallTest j c

def renPlaneTest (j : ℕ) (P : H →L[ℝ] H) : Set H :=
  sphere 0 1 ∩ {x | ‖x-P x‖ ≤ 2*renDepthRadius j}

theorem renBallTest_measurable (j : ℕ) (c : H) :
    MeasurableSet (renBallTest j c) := isClosed_closedBall.measurableSet

theorem renCapTest_measurable (j : ℕ) (c : H) :
    MeasurableSet (renCapTest j c) := isClosed_sphere.measurableSet.inter (renBallTest_measurable j c)

theorem renPlaneTest_measurable (j : ℕ) (P : H →L[ℝ] H) :
    MeasurableSet (renPlaneTest j P) :=
  isClosed_sphere.measurableSet.inter
    ((isClosed_le (continuous_id.sub P.continuous).norm continuous_const).measurableSet)

/-- Closed-ball tests are enlarged by at most four times the original
radius, with center displacement bounded by the finest mesh. -/
theorem ren_ball_round_containment (x y : H) {d r R : ℝ}
    (hxy : dist x y ≤ d) (hd : d ≤ R) (hr : r ≤ R) :
    closedBall x r ⊆ closedBall y (2*R) := by
  intro z hz
  exact mem_closedBall.mpr (by linarith [dist_triangle z x y,mem_closedBall.mp hz])

/-- A single family simultaneously tests ball, cap and plane incidences
at all radii, with explicit polynomial size in the mesh. Its first
coordinate records the dyadic scale of every test. -/
theorem ren_all_dyadic_test_net (μ : Measure H) [μ.IsAddHaarMeasure]
    (μP : Measure (H →L[ℝ] H)) [μP.IsAddHaarMeasure]
    (N m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ F : Finset (ℕ × Set H),
      (F.card : ℝ) ≤ (renDepthRadius N)⁻¹ *
        ((2*R/renDepthRadius N+1)^Module.finrank ℝ H +
         (2/renDepthRadius N+1)^Module.finrank ℝ H +
         (2/renDepthRadius N+1)^Module.finrank ℝ (H →L[ℝ] H)) ∧
      (∀ p ∈ F, p.1 ≤ N ∧ MeasurableSet p.2 ∧
        ((∃ c ∈ closedBall (0:H) R, p.2 = renBallTest p.1 c) ∨
         (∃ c ∈ sphere (0:H) 1, p.2 = renCapTest p.1 c) ∨
         (∃ Q ∈ renPlaneOperators (H := H) m, p.2 = renPlaneTest p.1 Q))) ∧
      (∀ c ∈ closedBall (0:H) R, ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
        ∃ j B, (j,B) ∈ F ∧ r ≤ renDepthRadius j ∧ renDepthRadius j ≤ 2*r ∧
          closedBall c r ⊆ B ∧ ∃ y ∈ closedBall (0:H) R, B = renBallTest j y) ∧
      (∀ c ∈ sphere (0:H) 1, ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
        ∃ j B, (j,B) ∈ F ∧ r ≤ renDepthRadius j ∧ renDepthRadius j ≤ 2*r ∧
          sphere (0:H) 1 ∩ closedBall c r ⊆ B ∧ ∃ y ∈ sphere (0:H) 1, B = renCapTest j y) ∧
      (∀ W : Submodule ℝ H, Module.finrank ℝ W = m →
        ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
        ∃ j B, (j,B) ∈ F ∧ r ≤ renDepthRadius j ∧ renDepthRadius j ≤ 2*r ∧
          sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r} ⊆ B ∧
          ∃ P ∈ renPlaneOperators (H := H) m, B = renPlaneTest j P) := by
  classical
  let d := renDepthRadius N
  have hd : 0 < d := renDepthRadius_pos _
  obtain ⟨S,hS,hSnet⟩ := ren_bounded_test_net μ (closedBall (0:H) R) R d hR hd subset_rfl
  have hsubset : sphere (0:H) 1 ⊆ closedBall 0 1 :=
    fun _ h => mem_closedBall.mpr (mem_sphere.mp h).le
  obtain ⟨T,hT,hTnet⟩ := ren_bounded_test_net μ (sphere (0:H) 1) 1 d zero_le_one hd hsubset
  obtain ⟨P,hP,hPnet⟩ := ren_actual_projection_net μP m hd
  let L := Finset.range (N+1)
  let FS := (L.product S).image fun p => (p.1,renBallTest p.1 p.2.1)
  let FT := (L.product T).image fun p => (p.1,renCapTest p.1 p.2.1)
  let FP := (L.product P).image fun p => (p.1,renPlaneTest p.1 p.2.1)
  let F := FS ∪ FT ∪ FP
  have hcard : F.card ≤ L.card * (S.card+T.card+P.card) := by
    calc
      F.card ≤ (FS.card+FT.card)+FP.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ (L.card*S.card+L.card*T.card)+L.card*P.card := by
        gcongr
        · exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
        · exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
        · exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
      _ = _ := by ring
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · have hcast : (F.card:ℝ) ≤ (L.card:ℝ)*((S.card:ℝ)+(T.card:ℝ)+(P.card:ℝ)) := by
      exact_mod_cast hcard
    apply hcast.trans
    apply mul_le_mul
    · simpa [L] using renDepthRadius_card N
    · exact add_le_add (add_le_add hS (by simpa using hT)) hP
    · positivity
    · positivity
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨⟨j,c⟩,hj,h⟩ := Finset.mem_image.mp hp
        subst p
        exact ⟨by have := Finset.mem_range.mp (Finset.mem_product.mp hj).1; omega,renBallTest_measurable _ _,Or.inl ⟨c.1,c.2,rfl⟩⟩
      · obtain ⟨⟨j,c⟩,hj,h⟩ := Finset.mem_image.mp hp
        subst p
        exact ⟨by have := Finset.mem_range.mp (Finset.mem_product.mp hj).1; omega,renCapTest_measurable _ _,Or.inr (Or.inl ⟨c.1,c.2,rfl⟩)⟩
    · obtain ⟨⟨j,c⟩,hj,h⟩ := Finset.mem_image.mp hp
      subst p
      exact ⟨by have := Finset.mem_range.mp (Finset.mem_product.mp hj).1; omega,renPlaneTest_measurable _ _,Or.inr (Or.inr ⟨c.1,c.2,rfl⟩)⟩
  · intro c hc r hr hr'
    obtain ⟨j,hj,hlo,hhi⟩ := renDepthRadius_round N hr hr'
    obtain ⟨y,hy,hcy⟩ := hSnet ⟨c,hc⟩
    refine ⟨j,renBallTest j y.1,Finset.mem_union_left _ (Finset.mem_union_left _ ?_),hlo,hhi,?_,y.1,y.2,rfl⟩
    · exact Finset.mem_image.mpr ⟨(j,y),Finset.mem_product.mpr ⟨hj,hy⟩,rfl⟩
    · exact ren_ball_round_containment c y.1 hcy (hr.trans hlo) hlo
  · intro c hc r hr hr'
    obtain ⟨j,hj,hlo,hhi⟩ := renDepthRadius_round N hr hr'
    obtain ⟨y,hy,hcy⟩ := hTnet ⟨c,hc⟩
    refine ⟨j,renCapTest j y.1,Finset.mem_union_left _ (Finset.mem_union_right _ ?_),hlo,hhi,?_,y.1,y.2,rfl⟩
    · exact Finset.mem_image.mpr ⟨(j,y),Finset.mem_product.mpr ⟨hj,hy⟩,rfl⟩
    · exact inter_subset_inter_right _ (ren_ball_round_containment c y.1 hcy (hr.trans hlo) hlo)
  · intro W hW r hr hr'
    obtain ⟨j,hj,hlo,hhi⟩ := renDepthRadius_round N hr hr'
    obtain ⟨Q,hQ,hQnet⟩ := hPnet W hW
    refine ⟨j,renPlaneTest j Q.1,Finset.mem_union_right _ ?_,hlo,hhi,?_,Q.1,Q.2,rfl⟩
    · exact Finset.mem_image.mpr ⟨(j,Q),Finset.mem_product.mpr ⟨hj,hQ⟩,rfl⟩
    · rintro x ⟨hx,hxW⟩
      have hx' : ‖x‖ ≤ 1 := by have h := mem_sphere.mp hx; rw [dist_zero_right] at h; exact h.le
      have h := hQnet x hx' r hxW
      exact ⟨hx,by change ‖x-Q.1 x‖ ≤ 2*renDepthRadius j; have hδ : d ≤ r := hr; linarith⟩

end
end Falconer
