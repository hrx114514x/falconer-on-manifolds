import Falconer.RenScalarRobustConfiguration
import Falconer.RenLiLocalGrowth

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators
open Classical
set_option maxHeartbeats 300000
local notation "E" => EuclideanSpace ℝ (Fin 2)

def renPlanarVec (x y : ℝ) : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x,y]

@[simp] theorem renPlanarVec_zero (x y : ℝ) : renPlanarVec x y 0=x := rfl
@[simp] theorem renPlanarVec_one (x y : ℝ) : renPlanarVec x y 1=y := rfl

theorem renPlanar_norm_sq (p : E) : ‖p‖^2=(p 0)^2+(p 1)^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp [Real.norm_eq_abs,sq_abs]

theorem renPlanar_norm_le (p : E) : ‖p‖ ≤ |p 0|+|p 1| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [renPlanar_norm_sq]
  nlinarith only [sq_abs (p 0),sq_abs (p 1),mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

def renPlanarSlopeAxis (a : ℝ) : E :=
  renPlanarVec (1/Real.sqrt (1+a^2)) (a/Real.sqrt (1+a^2))

theorem renPlanarSlopeAxis_unit (a : ℝ) : ‖renPlanarSlopeAxis a‖=1 := by
  have hA : 0 < Real.sqrt (1+a^2) := Real.sqrt_pos.2 (by positivity)
  have hs : Real.sqrt (1+a^2)^2=1+a^2 := Real.sq_sqrt (by positivity)
  have H' : ‖renPlanarSlopeAxis a‖^2=1 := by
    rw [renPlanar_norm_sq]
    unfold renPlanarSlopeAxis
    simp only [renPlanarVec_zero,renPlanarVec_one,div_pow,one_pow]
    rw [←add_div,hs,div_self (by positivity : 1+a^2≠0)]
  nlinarith only [H',norm_nonneg (renPlanarSlopeAxis a)]

def renPlanarDet (v w : E) : ℝ := v 0*w 1-v 1*w 0

def renPlanarProjection (v p : E) : ℝ := v 0*p 0+v 1*p 1

theorem renPlanarProjection_inner (v p : E) : renPlanarProjection v p=inner v p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [Fin.sum_univ_two]
  simp [renPlanarProjection,mul_comm]

def renPlanarSchubertCenter (B : ℝ) (w : E) : ℝ :=
  if 1/(2*(B+1)) ≤ |w 0| then w 1/w 0 else 0

def renPlanarSchubertCost (B : ℝ) : ℝ := 2*B*(B+1)^2

/-- Actual unit-axis determinant cap is contained in one original
bounded slope interval of controlled radius. This is the exact
rank-one Schubert test, without angular discretization. -/
theorem renPlanarSchubert_det_cap {B a r : ℝ} (hB : 1 ≤ B) (ha : |a| ≤ B) (hr : 0 ≤ r)
    (w : E) (hw : ‖w‖=1)
    (hdet : |renPlanarDet (renPlanarSlopeAxis a) w| ≤ r) :
    |a-renPlanarSchubertCenter B w| ≤ renPlanarSchubertCost B*r := by
  let A:=Real.sqrt (1+a^2)
  let c:=1/(2*(B+1))
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hAup : A ≤ B+1 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith
    · have H := pow_le_pow_left₀ (abs_nonneg a) ha 2
      rw [sq_abs] at H
      nlinarith only [H,hB]
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1/2 := by unfold c; apply (div_le_iff₀ (by positivity)).2; linarith
  have hdet' : |w 1-a*w 0| ≤ A*r := by
    unfold renPlanarDet renPlanarSlopeAxis at hdet
    simp only [renPlanarVec_zero,renPlanarVec_one,one_div] at hdet
    have he : (Real.sqrt (1+a^2))⁻¹*w 1-a/Real.sqrt (1+a^2)*w 0=(w 1-a*w 0)/A := by
      unfold A
      ring
    rw [he,abs_div,abs_of_pos hA,div_le_iff₀ hA] at hdet
    exact hdet.trans_eq (mul_comm _ _)
  have hcost : renPlanarSchubertCost B= B*(B+1)/c := by
    unfold renPlanarSchubertCost c
    field_simp
    ring
  by_cases hc0 : c ≤ |w 0|
  · have hw0 : w 0≠0 := abs_pos.mp (hc.trans_le hc0)
    rw [renPlanarSchubertCenter,if_pos hc0]
    have he : a-w 1/w 0=-(w 1-a*w 0)/w 0 := by field_simp [hw0] <;> ring
    rw [he,abs_div,abs_neg]
    calc
      _  ≤  A*r/c := div_le_div₀ (by positivity) hdet' hc hc0
      _  ≤  (B+1)*r/c := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAup hr) hc.le
      _  ≤  renPlanarSchubertCost B*r := by
        rw [hcost,div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hc.le
        nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ (B+1)*r by positivity)]
  · have hwabs : 1 ≤ |w 0|+|w 1| := by simpa [hw] using renPlanar_norm_le w
    have hw1 : 1/2 ≤ |w 1| := by linarith [lt_of_not_ge hc0]
    have H : |w 1|≤|w 1-a*w 0|+|a| * |w 0| := by
      have H' := abs_add_le (w 1-a*w 0) (a*w 0)
      rw [sub_add_cancel,abs_mul] at H'
      exact H'
    have H' : c ≤ |w 1-a*w 0| := by
      have hcB : (B+1)*c=1/2 := by unfold c; field_simp; ring
      have Hmul := mul_le_mul ha (le_of_lt (lt_of_not_ge hc0)) (abs_nonneg _) (by linarith)
      linarith only [H,hw1,Hmul,hcB]
    rw [renPlanarSchubertCenter,if_neg hc0,sub_zero]
    apply ha.trans
    rw [hcost,div_mul_eq_mul_div,le_div_iff₀ hc]
    have HH := H'.trans (hdet'.trans (mul_le_mul_of_nonneg_right hAup hr))
    nlinarith only [mul_le_mul_of_nonneg_left HH (show 0 ≤ B by linarith)]

/-- Strictly separated finite sets have exactly their cardinality as
minimal closed-ball cover. This is metric-general and includes
actual planar original product subsets. -/
theorem renBSGBallNum_metric_separated {X : Type*} [PseudoMetricSpace X]
    (P : Finset X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ p∈P,∀ q∈P,p≠q → 2*δ < dist p q) :
    renBSGBallNum δ (P:Set X)=P.card := by
  have hP : renBSGFiniteBallCover δ (P:Set X) P := fun p hp=>⟨p,hp,by simpa using hδ⟩
  apply le_antisymm (renBSGBallNum_le δ _ P hP)
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ (P:Set X) ⟨P,hP⟩
  have H (p : ↥P) : ∃ c : ↥C,dist (p:X) (c:X) ≤ δ := by
    obtain ⟨c,hc,hd⟩ := hC p p.property
    exact ⟨⟨c,hc⟩,hd⟩
  choose f hf using H
  have hi : Function.Injective f := by
    intro p q he
    by_contra Hneq
    have Hd := dist_triangle (p:X) (f p:X) (q:X)
    rw [dist_comm (f p:X) (q:X),he] at Hd
    have hs := hsep p p.property q q.property (fun h=>Hneq (Subtype.ext h))
    have Hp := hf p
    rw [he] at Hp
    linarith [Hp,hf q]
  have HH := Fintype.card_le_of_injective f hi
  simpa [hcard] using HH

end
end Falconer
