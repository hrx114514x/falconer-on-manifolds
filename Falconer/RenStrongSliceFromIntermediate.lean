import Falconer.RenGraphProductStrongReduction
import Falconer.RenProjectionFiniteExhaustion

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Intermediate weak strong-slicing assertion, exactly corresponding to
Ren Theorem 3.7 on a single family. The original finite scalar labels
are retained; output is a nonempty original subset with few bad labels. -/
def renGraphIntermediateAffineSliceAt
    (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (k : ℕ)
    (τ κ By Bt e Ky Kt M θ : ℝ) (L : ℕ) (β : ℝ) : Prop :=
  ∀ (U : RenGraphNetTube d) (o : Fin d→ℝ) (Y : Finset ℤ) (S : Finset (RenGraphNetTube d)),
    Y.Nonempty →
    (∀ y∈Y,|o U.chart+δ*(y:ℝ)|≤By) →
    (∀ c r,δ≤r → r≤1 →
      ((Y.filter fun y:ℤ=>|o U.chart+δ*(y:ℝ)-c|≤r).card:ℝ)≤Ky*Y.card*r^τ) →
    M≤(S.card:ℝ) →
    (∀ t∈S,t.canonical ∧ t.chart=U.chart ∧ (∀ i,|t.sl δ i|≤1) ∧ ∀ i,|t.it δ i|≤Bt) →
    (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k+1 → ∀ r≥δ,
      ((renPlateTubeBand S (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection c r).card:ℝ)≤Kt*S.card*r^κ) →
    ∃ F⊆S,F.Nonempty ∧
      ((Y.filter fun y:ℤ=>y∈renProjectionBad F (fun (y:ℤ) t=>U.productSliceAddr δ (o U.chart+δ*(y:ℝ)) t) θ L).card:ℝ)≤β*Y.card

/-- Original actual residual subsets inherit the strong tube profile
with precisely the reciprocal relative-size loss. Applying finite
exhaustion yields the full strong slicing predicate. -/
theorem renGraphStrongAffineSlice_from_intermediate
    (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (k : ℕ)
    (τ κ By Bt e Ky Kt Kt' M M' θ a Lmax β β' ρ γ : ℝ) (L : ℕ)
    (hδ : 0<δ) (hM : 0<M) (hKt : 0≤Kt) (hθ : 0≤θ) (hρ : 0<ρ) (hγ : 0<γ) (hβ' : 0≤β')
    (hslack : θ<a-ρ-γ) (hM' : M'≤ρ*M) (hKt' : Kt/ρ≤Kt')
    (hLmax : 0≤Lmax) (hL : ⌊Lmax⌋₊≤L) (hβ : β'/γ≤β)
    (hWeak : renGraphIntermediateAffineSliceAt b δ k τ κ By Bt e Ky Kt' M' θ L β') :
    renGraphStrongAffineSliceAt b δ k τ κ By Bt e Ky Kt M a Lmax β := by
  intro U o Y T hY hYb hYp hT hTg hTp
  have hTn : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast hM.trans_le hT)
  let π := fun (y:ℤ) t=>U.productSliceAddr δ (o U.chart+δ*(y:ℝ)) t
  have hResidual (F : Finset (RenGraphNetTube d)) (hF : F⊆T) (hFsize : ρ*(T.card:ℝ)<F.card) :
      ∃ G⊆F,G.Nonempty ∧ ((Y.filter fun y=>y∈renProjectionBad G π θ L).card:ℝ)≤β'*Y.card := by
    have hFmin : M'≤(F.card:ℝ) := hM'.trans ((mul_le_mul_of_nonneg_left hT hρ.le).trans hFsize.le)
    apply hWeak U o Y F hY hYb hYp hFmin (fun t ht=>hTg t (hF ht))
    intro c W hW r hr
    let Wt := renPlateTubeBand T (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection c r
    let Wf := renPlateTubeBand F (fun t=>t.physicalPerpAnchor b δ) (fun t=>t.physicalAxis b δ)
        e Wᗮ.orthogonalProjection c r
    have hSub : Wf⊆Wt := fun t ht=>Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
    have hh : (T.card:ℝ)≤F.card/ρ := (le_div_iff₀ hρ).mpr (by simpa [mul_comm] using hFsize.le)
    change (Wf.card:ℝ)≤Kt'*F.card*r^κ
    calc
      _ ≤ (Wt.card:ℝ) := by exact_mod_cast Finset.card_le_card hSub
      _ ≤ Kt*T.card*r^κ := hTp c W hW r hr
      _ ≤ Kt*(F.card/ρ)*r^κ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hKt)
        (Real.rpow_nonneg (hδ.le.trans hr) _)
      _ = (Kt/ρ)*F.card*r^κ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKt' (Nat.cast_nonneg _))
        (Real.rpow_nonneg (hδ.le.trans hr) _)
  have hStrong := renProjection_finite_exhaustion Y T hTn π β' ρ γ θ a hβ' hγ hθ hslack L ⌊Lmax⌋₊ hL hResidual
  have he : (Y.filter fun y:ℤ=>∃ V⊆T,a*(T.card:ℝ)≤V.card ∧ ((V.image (π y)).card:ℝ)≤Lmax)=
      Y.filter (fun y=>y∈renProjectionBad T π a ⌊Lmax⌋₊) := by
    ext y
    simp only [Finset.mem_filter,renProjectionBad,Set.mem_setOf_eq]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨V,hV,hc,himg⟩
      exact ⟨V,hV,hc,(Nat.le_floor_iff hLmax).mpr himg⟩
    · rintro ⟨V,hV,hc,himg⟩
      exact ⟨V,hV,hc,(Nat.le_floor_iff hLmax).mp himg⟩
  change ((Y.filter fun y:ℤ=>∃ V⊆T,a*(T.card:ℝ)≤V.card ∧ ((V.image (π y)).card:ℝ)≤Lmax).card:ℝ)≤β*Y.card
  rw [he]
  exact hStrong.trans (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _))

end
end Falconer
