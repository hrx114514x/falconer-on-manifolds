import Falconer.RenPlaneNets
import Falconer.RenGramWitness
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- An actual unit-sphere direction law with cap exponent q automatically
has positive decay exponent q−k near every (k+1)-plane, whenever q>k.
The proof uses the codimension-one annular packing cover in the true
subspace, not ambient balls. It applies to a normalized bad-angle law,
including the even-dimensional no-integer contact branch. -/
theorem ren_cap_implies_rank_plane
    (ν : Measure E) [IsFiniteMeasure ν] (hν : ν univ≤1)
    (hsphere : ν (sphere (0:E) 1)ᶜ=0)
    {δ q K : ℝ} (hδ : 0<δ) (hq : 0≤q) (hK : 1≤K)
    (hcap : ∀ v r, δ≤r → r≤1 → ν (closedBall v r)≤ENNReal.ofReal (K*r^q))
    (k : ℕ) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k+1)
    (r : ℝ) (hrδ : δ≤r) (hr1 : r≤1) :
    ν {x | ‖Wᗮ.orthogonalProjection x‖≤r} ≤
      ENNReal.ofReal ((2*(k+1:ℕ)*3^k*3^q*K)*r^(q-(k:ℝ))) := by
  classical
  have hr : 0<r := hδ.trans_le hrδ
  let b := Module.finBasis ℝ W
  let μ : Measure W := b.addHaar
  haveI : μ.IsAddHaarMeasure := by dsimp only [μ]; infer_instance
  let i : Fin (Module.finrank ℝ W) := ⟨0,by omega⟩
  let v := b i
  have hv : v≠0 := b.ne_zero i
  let v₀ : sphere (0:W) 1 := ⟨renUnit v,by rw [mem_sphere_zero_iff_norm]; exact renUnit_norm hv⟩
  have hcap' (y : sphere (0:W) 1) :
      ν.real (closedBall (W.subtypeₗᵢ y.1) (3*r))≤(3^q*K)*r^q := by
    have hB : ν (closedBall (W.subtypeₗᵢ y.1) (3*r))≤ENNReal.ofReal (K*(3*r)^q) := by
      by_cases hr' : 3*r≤1
      · exact hcap _ _ (by linarith) hr'
      · have hR : 1≤K*(3*r)^q := one_le_mul_of_one_le_of_one_le hK
          (Real.one_le_rpow (le_of_not_ge hr') hq)
        exact (measure_mono (subset_univ _)).trans (hν.trans (by simpa using ENNReal.ofReal_le_ofReal hR))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rw [ENNReal.toReal_ofReal (by positivity),Real.mul_rpow (by norm_num) hr.le] at hreal
    exact hreal.trans_eq (by ring)
  have hmass := ren_plane_band_mass ν μ W.subtypeₗᵢ k hW v₀ hr hr1
    (C:=3^q*K) (by positivity) hcap'
  let A := {x : E | ‖Wᗮ.orthogonalProjection x‖≤r}
  let S := {x : E | ‖x‖=1 ∧ ∃ z : W, ‖x-W.subtypeₗᵢ z‖≤r}
  have hsub : A∩sphere (0:E) 1 ⊆ S := by
    intro x hx
    refine ⟨mem_sphere_zero_iff_norm.mp hx.2,W.orthogonalProjection x,?_⟩
    have he : (Wᗮ.orthogonalProjection x:E)=x-(W.orthogonalProjection x:E) :=
      W.orthogonalProjection_orthogonal_val x
    change ‖x-(W.orthogonalProjection x:E)‖≤r
    rw [←he,Submodule.norm_coe]
    exact hx.1
  have hAE : ∀ᵐ x ∂ν, x∈sphere (0:E) 1 := by exact ae_iff.mpr hsphere
  have hmeq : ν A=ν (A∩sphere (0:E) 1) := by
    apply measure_congr
    filter_upwards [hAE] with x hx
    exact propext ⟨fun ha => ⟨ha,hx⟩,And.left⟩
  have hreal : ν.real A ≤ (2*(k+1:ℕ)*3^k*3^q*K)*r^(q-(k:ℝ)) := by
    calc
      _ = ν.real (A∩sphere (0:E) 1) := by simp only [measureReal_def, hmeq]
      _ ≤ ν.real S := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ _ := by
        change ν.real S≤_ at hmass
        push_cast
        exact hmass.trans_eq (by ring)
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν A)]
  exact ENNReal.ofReal_le_ofReal hreal

end
end Falconer
