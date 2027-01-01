import Falconer.RenScalarWeightedDensity

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

theorem renSliceScalarMass_subset (A B : Finset ℝ) (w : ℝ → ℝ)
    (hBA : B⊆A) (hw : ∀ x∈A,0≤w x) (c r : ℝ) :
    renSliceScalarMass B w c r ≤ renSliceScalarMass A w c r := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hBA)
  intro x hx _
  exact hw x (Finset.mem_filter.mp hx).1

theorem renSliceScalarMass_normalize (A : Finset ℝ) (w : ℝ → ℝ) (M c r : ℝ) :
    renSliceScalarMass A (fun x => w x/M) c r = renSliceScalarMass A w c r/M := by
  simp [renSliceScalarMass,Finset.sum_div]

/-- Localized original subfamily: every admissible smaller ball has
relative weighted mass ≤2(r/r₀)^α. The diameter is quantitatively
positive and larger than the original mesh. All endpoints are actual
original generators, not new external scalars. -/
theorem renSliceScalar_localized (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A,0≤w x) (ht : ∑ x∈A,w x=1)
    {δ α C L : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/4) (hα : 0<α)
    (hC : 0<C) (hL : 0≤L) (hA : ∀ x∈A,|x|≤L)
    (hF : ∀ c r, δ≤r → r≤1 → renSliceScalarMass A w c r ≤ C*r^(2*α))
    (hsmall : δ^α<1/(4*C*(4*L+2))) :
    ∃ (B : Finset ℝ) (u v r M : ℝ),
      B⊆A ∧ u∈B ∧ v∈B ∧
      (∀ x∈B,u≤x ∧ x≤v) ∧
      0<M ∧ (∑ x∈B,w x)=M ∧
      δ≤r ∧ r≤1/4 ∧ δ<v-u ∧ v-u≤2*r ∧
      1/(4*C*(4*L+2))≤(v-u)^α ∧
      (∀ c t, δ≤t → t≤r →
        renSliceScalarMass B (fun x => w x/M) c t ≤ 2*(t/r)^α) := by
  let ℓ : ℝ := 1/(4*L+2)
  have hℓ : 0<ℓ := by dsimp [ℓ]; positivity
  obtain ⟨c₀,hc₀⟩ := renSliceScalar_quarter_mass A w hw ht hL hA
  obtain ⟨c,r,hrδ,hr1,hlo,hM,hcomp⟩ :=
    renSliceScalar_density_select A w hw ht hδ hδ1 hα.le hℓ hc₀
  let B := A.filter (fun x => |x-c|≤r)
  let M := renSliceScalarMass A w c r
  have hM0 : 0<M := hM
  have hB : B⊆A := Finset.filter_subset _ _
  have hsum : (∑ x∈B,w x)=M := rfl
  have hBn : B.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hsum
    simp at hsum
    linarith
  let u := B.min' hBn
  let v := B.max' hBn
  have hu : u∈B := Finset.min'_mem _ _
  have hv : v∈B := Finset.max'_mem _ _
  have hspan (x) (hx : x∈B) : u≤x ∧ x≤v :=
    ⟨Finset.min'_le _ _ hx,Finset.le_max' _ _ hx⟩
  let D := v-u
  have hD0 : 0≤D := sub_nonneg.mpr (hspan u hu).2
  have hD2 : D≤2*r := by
    have hu' := abs_le.mp (Finset.mem_filter.mp hu).2
    have hv' := abs_le.mp (Finset.mem_filter.mp hv).2
    dsimp [D]
    linarith
  have hr0 : 0<r := hδ.trans_le hrδ
  have hratio : ℓ/(2*C)≤r^α := by
    have H := (le_div_iff₀ (Real.rpow_pos_of_pos hr0 α)).mp hlo
    have H' := hF c r hrδ (hr1.trans (by norm_num))
    rw [show 2*α=α+α by ring,Real.rpow_add hr0] at H'
    apply (div_le_iff₀ (by positivity : 0<2*C)).mpr
    apply (le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr0 α))
    nlinarith [H,H']
  have hcompB (c t : ℝ) (htδ : δ≤t) (htr : t≤r) :
      renSliceScalarMass B (fun x => w x/M) c t≤2*(t/r)^α := by
    have ht0 := hδ.trans_le htδ
    have HH := hcomp c t htδ (htr.trans hr1)
    have HH' := (div_le_iff₀ (Real.rpow_pos_of_pos ht0 α)).mp HH
    rw [renSliceScalarMass_normalize]
    apply (div_le_iff₀ hM0).mpr
    rw [Real.div_rpow ht0.le hr0.le]
    apply (renSliceScalarMass_subset A B w hB hw c t).trans
    convert HH' using 1 <;> ring
  have hfull (t : ℝ) (hDt : D≤t) :
      renSliceScalarMass B (fun x => w x/M) u t=1 := by
    have he : B.filter (fun x => |x-u| ≤ t)=B := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      rw [abs_of_nonneg (sub_nonneg.mpr (hspan x hx).1)]
      exact (sub_le_sub_right (hspan x hx).2 _).trans hDt
    rw [renSliceScalarMass_normalize,renSliceScalarMass,he,hsum,div_self hM0.ne']
  have hCℓ : ℓ/(4*C)=1/(4*C*(4*L+2)) := by dsimp [ℓ]; field_simp [hC.ne',show 4*L+2 ≠ 0 by positivity] <;> ring
  have hδD : δ<D := by
    by_contra hnot
    have hn : D≤δ := le_of_not_gt hnot
    have H := hcompB u δ le_rfl hrδ
    rw [hfull δ hn,Real.div_rpow hδ.le hr0.le] at H
    have H' := (le_div_iff₀ (Real.rpow_pos_of_pos hr0 α)).mp
      (show 1≤(2*δ^α)/r^α by rw [mul_div_assoc]; exact H)
    have HH := hratio
    rw [←hCℓ] at hsmall
    have He : ℓ/(2*C)=2*(ℓ/(4*C)) := by ring
    rw [He] at HH
    linarith
  have hDpow : ℓ/(4*C)≤D^α := by
    by_cases hDr : D≤r
    · have H := hcompB u D hδD.le hDr
      rw [hfull D le_rfl,Real.div_rpow hD0 hr0.le] at H
      have H' := (le_div_iff₀ (Real.rpow_pos_of_pos hr0 α)).mp
        (show 1≤(2*D^α)/r^α by rw [mul_div_assoc]; exact H)
      have He : ℓ/(2*C)=2*(ℓ/(4*C)) := by ring
      rw [He] at hratio
      linarith
    · have H := Real.rpow_le_rpow hr0.le (le_of_not_ge hDr) hα.le
      have He : ℓ/(2*C)=2*(ℓ/(4*C)) := by ring
      rw [He] at hratio
      linarith [show 0≤ℓ/(4*C) by positivity]
  exact ⟨B,u,v,r,M,hB,hu,hv,hspan,hM0,hsum,hrδ,hr1,hδD,hD2,by rwa [hCℓ] at hDpow,hcompB⟩

end
end Falconer
