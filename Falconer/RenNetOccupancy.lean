import Falconer.RenDyadicNets
import Falconer.RenSamplingMoment

/-! Occupancy is counted on labels before deduplication. Tagging the
test family prevents a ball, cap and plane with an identical underlying
set from accidentally sharing different exponent thresholds. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
set_option linter.unusedSectionVars false

theorem renSampleOccupancy_mono {X : Type*} {n : ℕ} {A B : Set X}
    (h : A ⊆ B) (x : Fin n → X) :
    renSampleOccupancy A x ≤ renSampleOccupancy B x := by
  classical
  unfold renSampleOccupancy
  exact Fintype.card_le_of_injective
    (fun i : {i : Fin n // x i ∈ A} => (⟨i.1,h i.2⟩ : {i : Fin n // x i ∈ B}))
    (fun i j hij => Subtype.ext (congrArg (fun k : {i : Fin n // x i ∈ B} => k.1) hij))

theorem renSampleOccupancy_transfer {X : Type*} {n : ℕ} {A B : Set X}
    (hsub : A ⊆ B) (x : Fin n → X) {C b r ρ : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hround : ρ ≤ 2*r)
    (hocc : (renSampleOccupancy B x : ℝ) ≤ C*ρ^b) :
    (renSampleOccupancy A x : ℝ) ≤ C*2^b*r^b := by
  calc
    _ ≤ (renSampleOccupancy B x : ℝ) := by exact_mod_cast renSampleOccupancy_mono hsub x
    _ ≤ C*ρ^b := hocc
    _ ≤ C*(2*r)^b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ hround hb) hC
    _ = _ := by rw [Real.mul_rpow (by norm_num) hr, mul_assoc]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (H →L[ℝ] H)] [BorelSpace (H →L[ℝ] H)]

def renTestShape (R : ℝ) (m : ℕ) (tag : Fin 3) (j : ℕ) (B : Set H) : Prop :=
  if tag = 0 then ∃ c ∈ closedBall (0:H) R, B = renBallTest j c
  else if tag = 1 then ∃ c ∈ sphere (0:H) 1, B = renCapTest j c
  else ∃ Q ∈ renPlaneOperators (H := H) m, B = renPlaneTest j Q

def renTaggedTests (F : Finset (ℕ × Set H)) (R : ℝ) (m : ℕ) :
    Finset (Fin 3 × (ℕ × Set H)) := by
  classical
  exact (Finset.univ.product F).filter fun p => renTestShape R m p.1 p.2.1 p.2.2

theorem renTaggedTests_mem (F : Finset (ℕ × Set H)) (R : ℝ) (m : ℕ)
    (a : Fin 3) (j : ℕ) (B : Set H) :
    (a,(j,B)) ∈ renTaggedTests F R m ↔ (j,B) ∈ F ∧ renTestShape R m a j B := by
  classical
  simp [renTaggedTests]

theorem renTaggedTests_card (F : Finset (ℕ × Set H)) (R : ℝ) (m : ℕ) :
    (renTaggedTests F R m).card ≤ 3*F.card := by
  classical
  unfold renTaggedTests
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem renTaggedTests_measurable (F : Finset (ℕ × Set H)) (R : ℝ) (m : ℕ)
    (p : Fin 3 × (ℕ × Set H)) (hp : p ∈ renTaggedTests F R m) :
    MeasurableSet p.2.2 := by
  obtain ⟨_,h⟩ := (renTaggedTests_mem F R m p.1 p.2.1 p.2.2).mp hp
  unfold renTestShape at h
  split_ifs at h
  · obtain ⟨c,_,hc⟩ := h
    rw [hc]
    exact renBallTest_measurable _ _
  · obtain ⟨c,_,hc⟩ := h
    rw [hc]
    exact renCapTest_measurable _ _
  · obtain ⟨Q,_,hQ⟩ := h
    rw [hQ]
    exact renPlaneTest_measurable _ _

/-- A simultaneous union budget for the actual tagged tests, allowing each
tag and scale its own threshold. -/
theorem renTaggedTests_union (F : Finset (ℕ × Set H)) (R : ℝ) (m : ℕ)
    (μ : Measure H) [IsProbabilityMeasure μ] {n J : ℕ}
    (T : Fin 3 × (ℕ × Set H) → ℕ) (η : ℝ≥0∞)
    (hT : ∀ p ∈ renTaggedTests F R m, 2*J ≤ T p)
    (hpos : ∀ p ∈ renTaggedTests F R m, 0 < T p)
    (hbudget : ∀ p ∈ renTaggedTests F R m, ((n : ℝ≥0∞)*μ p.2.2)^J ≤
      ((((T p+1)/2 : ℕ):ℝ≥0∞)^J)*η) :
    Measure.pi (fun _ : Fin n => μ)
      {x | ∃ p ∈ renTaggedTests F R m, T p ≤ renSampleOccupancy p.2.2 x} ≤
      (3*F.card : ℕ) * η := by
  classical
  let I := ↥(renTaggedTests F R m)
  have h := renSampleOccupancy_union μ (n:=n) (J:=J) (I:=I)
    (fun p => p.1.2.2) (fun p => T p.1) (fun _ => η)
    (fun p => renTaggedTests_measurable F R m p.1 p.2)
    (fun p => hT p.1 p.2) (fun p => hbudget p.1 p.2) (fun p => hpos p.1 p.2)
  have he : {x : Fin n → H | ∃ p ∈ renTaggedTests F R m, T p ≤ renSampleOccupancy p.2.2 x} =
      {x : Fin n → H | ∃ p : I, T p.1 ≤ renSampleOccupancy p.1.2.2 x} := by
    ext x
    simp only [mem_setOf_eq]
    exact ⟨fun ⟨p,hp,hx⟩ => ⟨⟨p,hp⟩,hx⟩,fun ⟨p,hp⟩ => ⟨p.1,p.2,hp⟩⟩
  rw [he]
  refine h.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,I]
  exact mul_le_mul_right' (by exact_mod_cast renTaggedTests_card F R m) _

/-- Transfer all three exponents separately. The tested ρ is no larger
than 2r, so extending to arbitrary radii costs exactly 2^b(tag). -/
theorem renTaggedTests_all_radii (F : Finset (ℕ × Set H)) (R : ℝ) (m N n : ℕ)
    (x : Fin n → H) (C b : Fin 3 → ℝ)
    (hC : ∀ a, 0 ≤ C a) (hb : ∀ a, 0 ≤ b a)
    (hocc : ∀ a j B, (a,(j,B)) ∈ renTaggedTests F R m →
      (renSampleOccupancy B x : ℝ) ≤ C a*(renDepthRadius j)^(b a))
    (hball : ∀ c ∈ closedBall (0:H) R, ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
        ∃ j B, (j,B) ∈ F ∧ r ≤ renDepthRadius j ∧ renDepthRadius j ≤ 2*r ∧
          closedBall c r ⊆ B ∧ ∃ y ∈ closedBall (0:H) R, B = renBallTest j y)
    (hcap : ∀ c ∈ sphere (0:H) 1, ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
        ∃ j B, (j,B) ∈ F ∧ r ≤ renDepthRadius j ∧ renDepthRadius j ≤ 2*r ∧
          sphere (0:H) 1 ∩ closedBall c r ⊆ B ∧ ∃ y ∈ sphere (0:H) 1, B = renCapTest j y)
    (hplane : ∀ W : Submodule ℝ H, Module.finrank ℝ W = m →
        ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
        ∃ j B, (j,B) ∈ F ∧ r ≤ renDepthRadius j ∧ renDepthRadius j ≤ 2*r ∧
          sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r} ⊆ B ∧
          ∃ P ∈ renPlaneOperators (H := H) m, B = renPlaneTest j P) :
    (∀ c ∈ closedBall (0:H) R, ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
      (renSampleOccupancy (closedBall c r) x : ℝ) ≤ C 0*2^(b 0)*r^(b 0)) ∧
    (∀ c ∈ sphere (0:H) 1, ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
      (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall c r) x : ℝ) ≤ C 1*2^(b 1)*r^(b 1)) ∧
    (∀ W : Submodule ℝ H, Module.finrank ℝ W = m → ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 1 →
      (renSampleOccupancy (sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r}) x : ℝ) ≤ C 2*2^(b 2)*r^(b 2)) := by
  refine ⟨?_,?_,?_⟩
  · intro c hc r hr hr'
    obtain ⟨j,B,hF,_,hhi,hsub,y,hy,hB⟩ := hball c hc r hr hr'
    have htag := (renTaggedTests_mem F R m 0 j B).mpr ⟨hF,by simp only [renTestShape,if_pos rfl]; exact ⟨y,hy,hB⟩⟩
    exact renSampleOccupancy_transfer hsub x (hC _) (hb _) (renDepthRadius_pos j).le
      ((renDepthRadius_pos N).le.trans hr) hhi (hocc _ _ _ htag)
  · intro c hc r hr hr'
    obtain ⟨j,B,hF,_,hhi,hsub,y,hy,hB⟩ := hcap c hc r hr hr'
    have htag := (renTaggedTests_mem F R m 1 j B).mpr ⟨hF,by simp only [renTestShape,if_neg (show (1:Fin 3) ≠ 0 by decide),if_pos rfl]; exact ⟨y,hy,hB⟩⟩
    exact renSampleOccupancy_transfer hsub x (hC _) (hb _) (renDepthRadius_pos j).le
      ((renDepthRadius_pos N).le.trans hr) hhi (hocc _ _ _ htag)
  · intro W hW r hr hr'
    obtain ⟨j,B,hF,_,hhi,hsub,P,hP,hB⟩ := hplane W hW r hr hr'
    have htag := (renTaggedTests_mem F R m 2 j B).mpr ⟨hF,by simp only [renTestShape,if_neg (show (2:Fin 3) ≠ 0 by decide),if_neg (show (2:Fin 3) ≠ 1 by decide)]; exact ⟨P,hP,hB⟩⟩
    exact renSampleOccupancy_transfer hsub x (hC _) (hb _) (renDepthRadius_pos j).le
      ((renDepthRadius_pos N).le.trans hr) hhi (hocc _ _ _ htag)

end
end Falconer
