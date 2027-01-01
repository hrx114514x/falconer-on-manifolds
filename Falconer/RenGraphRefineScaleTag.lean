import Falconer.RenActualBushPhysical
import Falconer.RenKakeyaScale
import Falconer.RenActualBushPlateBridge

namespace Falconer
noncomputable section
open Classical Finset
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace RenGraphNetTube

/-- Exact integer tag reparametrization for a fixed common physical
dilation by 1/D. Slopes are unchanged as real numbers, and intercepts
scale by 1/D. The actual labels remain injective. -/
def refineScaleTag (D : ℕ) (t : RenGraphNetTube d) : RenGraphNetTube d :=
  ⟨t.chart,fun i=>(D:ℤ)*t.slope i,t.intercept⟩

theorem refineScaleTag_injective (D : ℕ) (hD : 0<D) :
    Function.Injective (refineScaleTag (d:=d) D) := by
  intro s t h
  have hchart := congrArg RenGraphNetTube.chart h
  have hsl := congrArg RenGraphNetTube.slope h
  have hit := congrArg RenGraphNetTube.intercept h
  have hsl' : s.slope=t.slope := by
    funext i
    have hh := congrFun hsl i
    change (D:ℤ)*s.slope i=(D:ℤ)*t.slope i at hh
    exact mul_left_cancel₀ (by exact_mod_cast hD.ne') hh
  cases s
  cases t
  simp only [refineScaleTag] at hchart hit
  congr

theorem refineScaleTag_canonical (D : ℕ) (t : RenGraphNetTube d) (ht : t.canonical) :
    (t.refineScaleTag D).canonical := by simp [refineScaleTag,canonical,ht.1,ht.2]

theorem refineScaleTag_sl (D : ℕ) (hD : 0<D) (δ : ℝ) (t : RenGraphNetTube d) :
    (t.refineScaleTag D).sl (δ/D)=t.sl δ := by
  have hD' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  funext i
  by_cases hi : i=t.chart
  · simp [refineScaleTag,sl,hi]
  · simp [refineScaleTag,sl,hi]
    field_simp [hD'] <;> ring

theorem refineScaleTag_it (D : ℕ) (hD : 0<D) (δ : ℝ) (t : RenGraphNetTube d) :
    (t.refineScaleTag D).it (δ/D)=(D:ℝ)⁻¹ • t.it δ := by
  have hD' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  funext i
  by_cases hi : i=t.chart
  · simp [refineScaleTag,it,hi]
  · simp [refineScaleTag,it,hi]
    field_simp [hD'] <;> ring

theorem refineScale_gridPoint (D : ℕ) (hD : 0<D) (δ : ℝ)
    (o : Fin d→ℝ) (p : Fin d→ℤ) :
    gridPoint (fun i=>o i/D) (δ/D) p=(D:ℝ)⁻¹ • gridPoint o δ p := by
  have hD' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  funext i
  simp [gridPoint]
  field_simp [hD'] <;> ring

theorem refineScaleTag_hit (D : ℕ) (hD : 0<D) (δ C : ℝ)
    (o : Fin d→ℝ) (p : Fin d→ℤ) (t : RenGraphNetTube d)
    (ht : t.hit δ (C*δ) (gridPoint o δ p)) :
    (t.refineScaleTag D).hit (δ/D) (C*(δ/D)) (gridPoint (fun i=>o i/D) (δ/D) p) := by
  intro i
  rw [refineScaleTag_sl D hD,refineScaleTag_it D hD,refineScale_gridPoint D hD]
  change |(D:ℝ)⁻¹*gridPoint o δ p i-(t.sl δ i*((D:ℝ)⁻¹*gridPoint o δ p t.chart)+(D:ℝ)⁻¹*t.it δ i)|≤_
  rw [show (D:ℝ)⁻¹*gridPoint o δ p i-(t.sl δ i*((D:ℝ)⁻¹*gridPoint o δ p t.chart)+(D:ℝ)⁻¹*t.it δ i)=
    (D:ℝ)⁻¹*(gridPoint o δ p i-(t.sl δ i*gridPoint o δ p t.chart+t.it δ i)) by ring,abs_mul]
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  rw [abs_of_nonneg (inv_nonneg.mpr hD'.le)]
  exact (mul_le_mul_of_nonneg_left (ht i) (inv_nonneg.mpr hD'.le)).trans_eq (by ring)

theorem refineScaleTag_axis (D : ℕ) (hD : 0<D) (δ : ℝ) (t : RenGraphNetTube d)
    (b : OrthonormalBasis (Fin d) ℝ E) :
    (t.refineScaleTag D).physicalAxis b (δ/D)=t.physicalAxis b δ := by
  simp only [physicalAxis,refineScaleTag_sl D hD]

theorem refineScaleTag_anchor (D : ℕ) (hD : 0<D) (δ : ℝ) (t : RenGraphNetTube d)
    (b : OrthonormalBasis (Fin d) ℝ E) :
    (t.refineScaleTag D).physicalPerpAnchor b (δ/D)=(D:ℝ)⁻¹ • t.physicalPerpAnchor b δ := by
  unfold physicalPerpAnchor physicalAnchor
  rw [refineScaleTag_axis D hD,refineScaleTag_it D hD,renGraphLift_smul,renPerpendicular_smul_real]

/-- Scaling down an original length-two axis segment gives a subsegment
of the new unit-axis tube. Thus a new plate containing the larger
new tube contains the rescaled original smaller tube, and the old
actual affine plate test applies at D*r with exact thickness e. -/
theorem refineScaleTag_plate_pullback
    (D : ℕ) (hD : 0<D) (δ e w : ℝ)
    (b : OrthonormalBasis (Fin d) ℝ E) (t : RenGraphNetTube d)
    (W : Submodule ℝ E) (c : E)
    (h : renPlateTubeInside ((t.refineScaleTag D).physicalPerpAnchor b (δ/D))
      ((t.refineScaleTag D).physicalAxis b (δ/D)) (e/D) Wᗮ.orthogonalProjection c w) :
    renPlateTubeInside (t.physicalPerpAnchor b δ) (t.physicalAxis b δ) e Wᗮ.orthogonalProjection ((D:ℝ) • c) ((D:ℝ)*w) := by
  rw [refineScaleTag_axis D hD,refineScaleTag_anchor D hD] at h
  let a := t.physicalPerpAnchor b δ
  let v := t.physicalAxis b δ
  let L := Wᗮ.orthogonalProjection
  intro x hx
  obtain ⟨s,hs,hnear⟩ := hx
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hD1 : (1:ℝ)≤D := by exact_mod_cast hD
  have hpar : |s/(D:ℝ)|≤1 := by
    rw [abs_div,abs_of_pos hD']
    exact (div_le_one hD').mpr (hs.trans hD1)
  have hscaled : ‖(D:ℝ)⁻¹ • x-((D:ℝ)⁻¹ • a+(s/(D:ℝ)) • v)‖≤e/D := by
    rw [show (D:ℝ)⁻¹ • x-((D:ℝ)⁻¹ • a+(s/(D:ℝ)) • v)=(D:ℝ)⁻¹ • (x-(a+s • v)) by
      rw [smul_sub,smul_add,smul_smul,div_eq_mul_inv,mul_comm s],norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hD'.le)]
    exact (mul_le_mul_of_nonneg_left hnear (inv_nonneg.mpr hD'.le)).trans_eq (by ring)
  have hb := h ((D:ℝ)⁻¹ • x) ⟨s/D,hpar,hscaled⟩
  change ‖L ((D:ℝ)⁻¹ • x-c)‖≤w at hb
  rw [show (D:ℝ)⁻¹ • x-c=(D:ℝ)⁻¹ • (x-(D:ℝ) • c) by rw [smul_sub,smul_smul,inv_mul_cancel₀ hD'.ne',one_smul],
    map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hD'.le)] at hb
  change ‖L (x-(D:ℝ) • c)‖≤(D:ℝ)*w
  apply (le_of_mul_le_mul_left _ (inv_pos.mpr hD'))
  rw [show (D:ℝ)⁻¹*((D:ℝ)*w)=w by field_simp]
  exact hb

/-- The exact same graph plate count after injective tag rescaling
inherits the original relative bound with only the fixed D^κ factor. -/
theorem refineScaleTag_plate_profile
    (D : ℕ) (hD : 0<D) (δ e κ K : ℝ) (hδ : 0<δ) (hκ : 0≤κ)
    (b : OrthonormalBasis (Fin d) ℝ E) (S : Finset (RenGraphNetTube d)) (k : ℕ)
    (hP : ∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k → ∀ r≥δ,
      ((renPlateTubeBand S (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection c r).card:ℝ)≤K*S.card*r^κ)
    (c : E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k) (r : ℝ) (hr : δ/D≤r) :
    let S' := S.image (refineScaleTag D)
    ((renPlateTubeBand S' (fun t=>t.physicalPerpAnchor b (δ/D)) (fun t=>t.physicalAxis b (δ/D))
      (e/D) Wᗮ.orthogonalProjection c r).card:ℝ)≤K*(D:ℝ)^κ*S'.card*r^κ := by
  dsimp only
  let f := refineScaleTag (d:=d) D
  let S' := S.image f
  have hD' : 0<(D:ℝ) := by exact_mod_cast hD
  have hDr : δ≤(D:ℝ)*r := by linarith [(div_le_iff₀ hD').mp hr]
  have hr0 : 0≤r := (div_pos hδ hD').le.trans hr
  let A := renPlateTubeBand S (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection ((D:ℝ) • c) ((D:ℝ)*r)
  let A' := renPlateTubeBand S' (fun t=>t.physicalPerpAnchor b (δ/D)) (fun t=>t.physicalAxis b (δ/D))
        (e/D) Wᗮ.orthogonalProjection c r
  have hsub : A'⊆A.image f := by
    intro t ht
    obtain ⟨htS,htP⟩ := Finset.mem_filter.mp ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp htS
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,refineScaleTag_plate_pullback D hD δ e r b s W c htP⟩,rfl⟩
  have hc : (A'.card:ℝ)≤A.card := by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hS' : S'.card=S.card := Finset.card_image_of_injective _ (refineScaleTag_injective D hD)
  change (A'.card:ℝ)≤K*(D:ℝ)^κ*S'.card*r^κ
  calc
    _ ≤ (A.card:ℝ) := hc
    _ ≤ K*S.card*((D:ℝ)*r)^κ := hP _ W hW _ hDr
    _ = _ := by rw [hS',Real.mul_rpow hD'.le hr0]; ring

end RenGraphNetTube
end
end Falconer
