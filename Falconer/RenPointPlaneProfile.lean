import Falconer.RenPlaneNets
import Falconer.RenWedgeProjectionFactor

namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
variable {d : ℕ} {X : Type*} [DecidableEq X]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Point ball counts give the exact positive plane exponent t-k
for bounded finite point labels. The covering is in the actual
affine rank-k plane, not ambient-dimensional. -/
theorem ren_point_plane_profile
    (P : Finset X) (x : X → E) (B δ K t : ℝ)
    (hB : 0≤B) (hδ : 0<δ) (hK : 1≤K) (ht : 0≤t)
    (hbound : ∀ p∈P,‖x p‖≤B)
    (hball : ∀ c : E,∀ r≥δ,((P.filter fun p=>‖x p-c‖≤r).card:ℝ)≤K*P.card*r^t)
    (c : E) (hc : ‖c‖≤B) (W : Submodule ℝ E) (k : ℕ) (hW : Module.finrank ℝ W=k)
    (r : ℝ) (hr : δ≤r) (hr1 : r≤1) :
    ((P.filter fun p=>‖Wᗮ.orthogonalProjection (x p-c)‖≤r).card:ℝ)≤
      ((4*B+1)^k*2^t*K)*P.card*r^(t-(k:ℝ)) := by
  have hr0 := hδ.trans_le hr
  let A := closedBall (0:W) (2*B)
  let b := Module.finBasis ℝ W
  let μ : Measure W := b.addHaar
  haveI : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  obtain ⟨S,hScard,hScover⟩ := ren_bounded_test_net μ A (2*B) r (by positivity) hr0 Subset.rfl
  let Z := P.filter fun p=>‖Wᗮ.orthogonalProjection (x p-c)‖≤r
  let H := fun z : A => P.filter fun p=>‖x p-(c+(z.1:E))‖≤2*r
  have hsub : Z⊆S.biUnion H := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).1
    have hres := (Finset.mem_filter.mp hp).2
    let w := W.orthogonalProjection (x p-c)
    have hw : ‖w‖≤2*B := by
      have h := (W.orthogonalProjection.le_opNorm (x p-c)).trans
        (by simpa using mul_le_mul_of_nonneg_right W.orthogonalProjection_norm_le (norm_nonneg (x p-c)))
      exact h.trans ((norm_sub_le _ _).trans (by linarith [hbound p hpp]))
    let a : A := ⟨w,by simpa [A,mem_closedBall,dist_zero_right] using hw⟩
    obtain ⟨z,hz,hnear⟩ := hScover a
    refine Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨hpp,?_⟩⟩
    have he : (Wᗮ.orthogonalProjection (x p-c):E)=(x p-c)-(w:E) := W.orthogonalProjection_orthogonal_val _
    have hh : ‖(w:E)-(z.1:E)‖≤r := by
      change ‖w-z.1‖≤r
      simpa [dist_eq_norm,a] using hnear
    have hh' : ‖x p-c-(w:E)‖≤r := by rw [←he]; exact hres
    rw [show x p-(c+(z.1:E))=(x p-c-(w:E))+((w:E)-(z.1:E)) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hsum : (Z.card:ℝ)≤(S.card:ℝ)*(K*P.card*(2*r)^t) := by
    calc
      _ ≤ ((S.biUnion H).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ z∈S,((H z).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _z∈S,K*P.card*(2*r)^t :=
        Finset.sum_le_sum fun z hz=>hball (c+(z.1:E)) (2*r) (by linarith)
      _ = _ := by simp
  have hb : (2*(2*B)/r+1)^k≤((4*B+1)/r)^k := by
    apply pow_le_pow_left₀ (by positivity)
    apply (le_div_iff₀ hr0).mpr
    field_simp [hr0.ne']
    nlinarith
  rw [hW] at hScard
  calc
    _ ≤ _ := hsum
    _ ≤ ((4*B+1)/r)^k*(K*P.card*(2*r)^t) := mul_le_mul_of_nonneg_right (hScard.trans hb) (by positivity)
    _ = _ := by
      rw [div_pow,Real.mul_rpow (by norm_num) hr0.le,←Real.rpow_natCast r k,Real.rpow_sub hr0]
      ring

end
end Falconer
