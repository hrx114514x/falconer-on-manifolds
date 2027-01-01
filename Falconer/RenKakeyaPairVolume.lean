import Falconer.RenKakeyaPairGeometry

/-! The adapted orthonormal-coordinate box gives an actual volume
bound for a slab of one axial coordinate and a bounded transverse
residual, without any covering-number premise. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical

variable {d : ℕ}

theorem renKakeyaPair_box_volume (u p : RenKakeyaSpace d)
    (hu : ‖u‖ = 1) (Ω : ℝ) (hΩ : 0 < Ω)
    (S : Set (RenKakeyaSpace d))
    (hax : ∀ x ∈ S, |⟪x-p,u⟫| ≤ 4/Ω)
    (hperp : ∀ x ∈ S, ‖renPerpendicular u (x-p)‖ ≤ 2) :
    volume S ≤ ENNReal.ofReal (8/Ω)*(4:ℝ≥0∞)^d := by
  let E := RenKakeyaSpace d
  have hv : Orthonormal ℝ ((↑) : ({u}:Set E) → E) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i:E) = u := mem_singleton_iff.mp i.property
    have hj : (j:E) = u := mem_singleton_iff.mp j.property
    have he : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp [hi,real_inner_self_eq_norm_sq,hu]
  obtain ⟨A,b,hA,hb⟩ := hv.exists_orthonormalBasis_extension
  let i₀ : A := ⟨u,hA (by simp)⟩
  have hbi : b i₀ = u := congrFun hb i₀
  let e := fun x : E => fun i : A => b.repr x i
  have hme : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_measurableEquiv A).comp b.measurePreserving_repr
  have hcoord (i : A) (x : E) :
      e x i-e p i = ⟪b i,x-p⟫ := by
    rw [inner_sub_right]
    simp only [e,OrthonormalBasis.repr_apply_apply]
  let Bnd := fun i : A => if i=i₀ then 4/Ω else 2
  have hbound (x : E) (hx : x ∈ S) (i : A) : |e x i-e p i| ≤ Bnd i := by
    rw [hcoord]
    by_cases hi : i=i₀
    · subst i
      rw [hbi,show ⟪u,x-p⟫ = ⟪x-p,u⟫ from real_inner_comm _ _]
      simpa [Bnd] using hax x hx
    · have horth : ⟪b i,u⟫ = 0 := by
        rw [← hbi]
        simpa [hi] using (orthonormal_iff_ite.mp b.orthonormal) i i₀
      have he : ⟪b i,renPerpendicular u (x-p)⟫ = ⟪b i,x-p⟫ := by
        rw [renPerpendicular,inner_sub_right,real_inner_smul_right,horth,mul_zero,sub_zero]
      rw [← he]
      calc
        _ ≤ ‖b i‖*‖renPerpendicular u (x-p)‖ := abs_real_inner_le_norm _ _
        _ = ‖renPerpendicular u (x-p)‖ := by rw [b.orthonormal.norm_eq_one i,one_mul]
        _ ≤ _ := by simpa [Bnd,hi] using hperp x hx
  let Box := Icc (e p-Bnd) (e p+Bnd)
  have hsub : S ⊆ e ⁻¹' Box := by
    intro x hx
    change e p-Bnd ≤ e x ∧ e x ≤ e p+Bnd
    constructor
    · intro i
      have hh := (abs_le.mp (hbound x hx i)).1
      change e p i-Bnd i ≤ e x i
      linarith
    · intro i
      have hh := (abs_le.mp (hbound x hx i)).2
      change e x i ≤ e p i+Bnd i
      linarith
  have hc : Fintype.card A = d := by
    have hh := Module.finrank_eq_card_finset_basis b.toBasis
    have hd : Module.finrank ℝ E = d := by simp [E,RenKakeyaSpace]
    simpa using hh.symm.trans hd
  apply (measure_mono hsub).trans
  rw [hme.measure_preimage isClosed_Icc.measurableSet.nullMeasurableSet]
  dsimp [Box]
  rw [Real.volume_Icc_pi]
  have hterm (i : A) : (e p+Bnd) i-(e p-Bnd) i = 2*Bnd i := by
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h₁ : ENNReal.ofReal (2*Bnd i₀) = ENNReal.ofReal (8/Ω) := by
    simp [Bnd]; congr 1; ring
  rw [h₁]
  apply mul_le_mul_left'
  have hrest : (∏ i ∈ Finset.univ.erase i₀, ENNReal.ofReal (2*Bnd i)) =
      (4:ℝ≥0∞)^(Finset.univ.erase i₀).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    norm_num [Bnd,hne]
  rw [hrest]
  exact pow_le_pow_right' (by norm_num) (Finset.card_erase_le.trans (by simpa using hc.le))

end
end Falconer
