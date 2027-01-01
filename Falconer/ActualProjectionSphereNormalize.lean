import Falconer.ActualProjectionSphereScale
import Falconer.AmbientNormalChart

open Set Metric Filter
open scoped ContDiff Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A true smooth scaled covector-vector field with flat identity
has uniformly positive magnitude and an inverse-Lipschitz normalized
direction on the actual sphere at all sufficiently small scales.
The scale and constants are independent of positions and angles. -/
theorem actual_covector_sphere_normalize
    (B : ℝ×(E×E)→E) (A : Set (ℝ×(E×E))) (hA : IsOpen A)
    (Z : Set E) (hZ : IsCompact Z) (ε : ℝ) (hε : 0<ε)
    (hKA : Icc (-(ε/2)) (ε/2) ×ˢ (sphere (0:E) 1 ×ˢ Z) ⊆ A)
    (hB : ContDiffOn ℝ ∞ B A)
    (hflat : ∀ w:E, ‖w‖=1 → ∀ z∈Z, B (0,(w,z))=w) :
    ∃ δ>0, δ≤ε ∧ ∀ a∈Icc (-(δ/2)) (δ/2), ∀ z∈Z,
      (∀ w:E, ‖w‖=1 → 1/2≤‖B (a,(w,z))‖ ∧ ‖B (a,(w,z))‖≤3/2) ∧
      (∀ w v:E, ‖w‖=1 → ‖v‖=1 →
        dist w v≤2*dist (radialNormalize (B (a,(w,z)))) (radialNormalize (B (a,(v,z))))) := by
  let S := sphere (0:E) 1
  let K := Icc (-(ε/2)) (ε/2)×ˢ(S×ˢZ)
  obtain ⟨L,hL,HL⟩ := smoothPatch_compact_open_lipschitz K A
    (isCompact_Icc.prod ((isCompact_sphere _ _).prod hZ)) hA hKA B (hB.of_le (by simp))
  let δ₀ := min ε L⁻¹
  have hδ₀ : 0<δ₀ := lt_min hε (inv_pos.mpr hL)
  have hδ₀ε : δ₀≤ε := min_le_left _ _
  have hK₀ : Icc (-(δ₀/2)) (δ₀/2)×ˢ(S×ˢZ)⊆K := by
    intro x hx
    exact ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,hx.2⟩
  have hsize : ∀ a∈Icc (-(δ₀/2)) (δ₀/2), ∀ z∈Z, ∀ w:E, ‖w‖=1 →
      1/2≤‖B (a,(w,z))‖ ∧ ‖B (a,(w,z))‖≤3/2 := by
    intro a ha z hz w hw
    have H := HL (a,(w,z)) (hK₀ ⟨ha,mem_sphere_zero_iff_norm.mpr hw,hz⟩)
      (0,(w,z)) ⟨⟨by linarith,by linarith⟩,mem_sphere_zero_iff_norm.mpr hw,hz⟩
    rw [hflat w hw z hz] at H
    have H' : ‖B (a,(w,z))-w‖≤L*|a| := by simpa [dist_eq_norm,Prod.dist_eq] using H
    have ha' : |a|≤δ₀/2 := abs_le.mpr ha
    have hδinv : δ₀≤L⁻¹ := min_le_right _ _
    have hsmall : L*|a|≤1/2 := by
      calc
        _ ≤ L*(L⁻¹/2) := mul_le_mul_of_nonneg_left (by linarith) hL.le
        _ = _ := by rw [← mul_div_assoc,mul_inv_cancel₀ hL.ne'] <;> norm_num
    have H₁ := norm_sub_norm_le (B (a,(w,z))) w
    have H₂ := norm_sub_norm_le w (B (a,(w,z)))
    rw [norm_sub_rev w _,hw] at H₂
    rw [hw] at H₁
    constructor <;> linarith
  let A' := A ∩ B ⁻¹' ({0}ᶜ : Set E)
  have hA' : IsOpen A' := hB.continuousOn.isOpen_inter_preimage hA isClosed_singleton.isOpen_compl
  have hK₀A' : Icc (-(δ₀/2)) (δ₀/2)×ˢ(S×ˢZ)⊆A' := by
    intro x hx
    refine ⟨hKA (hK₀ hx),?_⟩
    change B x≠0
    have H := (hsize x.1 hx.1 x.2.2 hx.2.2 x.2.1
      (mem_sphere_zero_iff_norm.mp hx.2.1)).1
    intro he
    rw [he,norm_zero] at H
    norm_num at H
  let G := radialNormalize ∘ B
  have hG : ContDiffOn ℝ ∞ G A' := by
    have Hb := hB.mono (show A'⊆A from Set.inter_subset_left)
    have Hne : ∀ x∈A', B x≠0 := fun x hx => hx.2
    exact ((Hb.norm ℝ Hne).inv (fun x hx => norm_ne_zero_iff.mpr (Hne x hx))).smul Hb
  have hGflat : ∀ w:E, ‖w‖=1 → ∀ z∈Z, G (0,(w,z))=w := by
    intro w hw z hz
    simp [G,hflat w hw z hz,radialNormalize,hw]
  obtain ⟨K',hK',HK'⟩ := actual_sphere_map_scale_chord_on_open G A' hA' Z hZ δ₀ hδ₀ hK₀A' hG hGflat
  let δ := min δ₀ K'⁻¹
  have hδ : 0<δ := lt_min hδ₀ (inv_pos.mpr hK')
  have hδδ₀ : δ≤δ₀ := min_le_left _ _
  refine ⟨δ,hδ,hδδ₀.trans hδ₀ε,?_⟩
  intro a ha z hz
  have ha₀ : a∈Icc (-(δ₀/2)) (δ₀/2) := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  refine ⟨fun w hw => hsize a ha₀ z hz w hw,?_⟩
  intro w v hw hv
  have ha' : |a|≤δ/2 := abs_le.mpr ha
  have hδK : δ≤K'⁻¹ := min_le_right _ _
  have hsmall : K'*|a|≤1/2 := by
    calc
      _ ≤ K'*(K'⁻¹/2) := mul_le_mul_of_nonneg_left (by linarith) hK'.le
      _ = _ := by rw [← mul_div_assoc,mul_inv_cancel₀ hK'.ne'] <;> norm_num
  exact actual_sphere_map_inverse_of_chord (G:=fun w => G (a,(w,z))) hsmall (HK' a ha₀ z hz w v hw hv)
end
end Falconer
