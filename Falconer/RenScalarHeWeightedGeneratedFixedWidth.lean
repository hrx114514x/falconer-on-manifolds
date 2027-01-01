import Falconer.RenScalarHeWeightedHelpers

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped Pointwise BigOperators Topology

set_option maxHeartbeats 3000000 in
/-- A weighted original scalar law generates a small interval via the
real He fat interval. The actual shifted cluster is in the second
ring stage of the original generators plus 1, and its true covering
lower bounds hold down to δ/M. No unit-sized homogeneous approximation
or precision below that fixed smaller scale is needed. -/
theorem renSliceScalar_weighted_generated_fixed_width
    {α τ : ℝ} (hα : 0<α) (hτ : 0<τ)
    (hHe : renRealHeFatInterval α) :
    ∃ e : ℝ,0<e ∧ ∃ j : ℕ, ∀ C₀ M : ℝ,0<C₀ → 1≤M → ∃ δ₀>0,∀ δ : ℝ,0<δ → δ≤δ₀ →
      ∀ (A : Finset ℝ) (w : ℝ→ℝ),
        (∀ a∈A,0≤w a) → (∑ a∈A,w a)=1 →
        (∀ a∈A,|a|≤δ^(-e)) →
        (∀ c r,δ≤r → r≤1 → renSliceScalarMass A w c r≤C₀*δ^(-e)*r^(2*α)) →
        ∀ v : ℝ, |v|≤δ^τ →
          ∃ a∈renScalarGenerated (insert 1 (A:Set ℝ)) j, |v-a| * M≤δ := by
  obtain ⟨r₀,hr₀,hr₀1,hHe⟩ := hHe
  let θ := τ/2
  have hθ : 0<θ := by positivity
  obtain ⟨u,hu,j,d₀,hd₀,hFat⟩ := hHe θ hθ
  let e := u/4
  have he : 0<e := by positivity
  refine ⟨e,he,2+j,?_⟩
  intro C₀ M hC₀ hM
  let h := r₀/2
  have hh : 0<h := by positivity
  let D := 2/h+2
  have hD : 0<D := by positivity
  have hM0 : 0<M := by linarith
  let C := C₀*M^α
  have hC : 0<C := by positivity
  obtain ⟨d₁,hd₁,hSmall⟩ := renLi_small_const_power (show 0<u/2 by positivity) (D*C)
  obtain ⟨d₂,hd₂,hSmall₂⟩ := renLi_small_const_power hθ (M^θ)
  refine ⟨min (min d₀ d₁) (min d₂ 1),lt_min (lt_min hd₀ hd₁) (lt_min hd₂ (by norm_num)),?_⟩
  intro δ hδ hδ0 A w hw ht hA hF v hv
  let L := δ^(-e)
  let ζ := δ/M
  have hδ1 : δ≤1 := hδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hζ : 0<ζ := by positivity
  have hζδ : ζ≤δ := div_le_self hδ.le hM
  have hζ1 : ζ≤1 := hζδ.trans hδ1
  have hζd : ζ≤d₀ := hζδ.trans (hδ0.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hL : 1≤L := by
    unfold L
    rw [Real.rpow_neg hδ.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hδ _)).mpr (Real.rpow_le_one hδ.le hδ1 he.le)
  have hL0 : 0<L := by linarith
  have hLinv : L⁻¹=δ^e := by unfold L; rw [Real.rpow_neg hδ.le,inv_inv]
  obtain ⟨c,hMass⟩ := renSliceScalar_fixed_mass A w hw ht hL0.le hh hA
  let B := A.filter (fun a=>|a-c|≤h/2)
  have hB : B⊆A := Finset.filter_subset _ _
  have hMassB : δ^e/D≤∑ a∈B,w a := by
    calc
      _ = 1/(D*L) := by rw [←hLinv]; ring
      _ ≤ 1/(2*L/h+2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        unfold D
        have h2 : 2≤2*L := by linarith
        calc
          _ ≤ 2*L/h+2*L := add_le_add_left h2 _
          _ = _ := by ring
      _ ≤ _ := hMass
  have hBn : B.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hMassB
    simp at hMassB
    exact (not_le_of_gt (div_pos (Real.rpow_pos_of_pos hδ _) hD)) hMassB
  obtain ⟨a₀,ha₀⟩ := hBn
  let b := 1-a₀
  let S := B.image (fun a=>a+b)
  have hSn : S.Nonempty := ⟨a₀+b,Finset.mem_image.mpr ⟨a₀,ha₀,rfl⟩⟩
  have hSr (a : ℝ) (ha : a∈S) : |a-1|<r₀ := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    have hz' := (Finset.mem_filter.mp hz).2
    have h₀' := (Finset.mem_filter.mp ha₀).2
    have hdist := abs_sub (z-c) (a₀-c)
    unfold b
    rw [show z+(1-a₀)-1=z-a₀ by ring]
    rw [show z-c-(a₀-c)=z-a₀ by ring] at hdist
    dsimp [h] at hz' h₀'
    linarith only [hdist,hz',h₀',hr₀]
  have hSgen : (S:Set ℝ)⊆renScalarGenerated (insert 1 (A:Set ℝ)) 2 := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    let U := insert 1 (A:Set ℝ)
    have haU : a∈U := Set.mem_insert_of_mem _ (hB ha)
    have h₀U : a₀∈U := Set.mem_insert_of_mem _ (hB ha₀)
    have hone : (1:ℝ)∈U := Set.mem_insert _ _
    have hdif : a-a₀∈renScalarGenerated U 1 := Or.inr ⟨a,haU,a₀,h₀U,Or.inr (Or.inl rfl)⟩
    have hOne : (1:ℝ)∈renScalarGenerated U 1 := Or.inl hone
    have hsum : (a-a₀)+1∈renScalarGenerated U 2 := Or.inr ⟨_,hdif,1,hOne,Or.inl rfl⟩
    convert hsum using 1 <;> unfold b <;> ring
  have hF' (c r : ℝ) (hr : ζ≤r) (hr1 : r≤1) :
      renSliceScalarMass A w c r≤C*L*r^α := by
    have hr0 : 0<r := hζ.trans_le hr
    have hmα : 1≤M^α := Real.one_le_rpow hM hα.le
    by_cases hδr : δ≤r
    · apply (hF c r hδr hr1).trans
      have hp : r^(2*α)≤r^α := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      calc
        _ ≤ C₀*L*r^α := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ _ := by unfold C; nlinarith [mul_le_mul_of_nonneg_left hmα (show 0≤C₀*L*r^α by positivity)]
    · apply (renSliceScalarMass_radius_mono A w hw c r δ (le_of_not_ge hδr)).trans
      apply (hF c δ le_rfl hδ1).trans
      have hδMr : δ≤M*r := by exact (div_le_iff₀ hM0).mp hr |>.trans_eq (mul_comm _ _)
      have hp : δ^(2*α)≤M^α*r^α := by
        calc
          _ ≤ δ^α := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
          _ ≤ (M*r)^α := Real.rpow_le_rpow hδ.le hδMr hα.le
          _ = _ := Real.mul_rpow hM0.le hr0.le
      calc
        _ ≤ C₀*L*(M^α*r^α) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by unfold C; ring
  have hsmall := hSmall δ hδ (hδ0.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hAbsorb : ζ^u*D*C*L≤δ^e := by
    calc
      _ ≤ δ^u*D*C*L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hζ.le hζδ hu.le) hD.le) hC.le) hL0.le
      _ = (D*C)*δ^(u-e) := by
        unfold L
        calc
          _ = (D*C)*(δ^u*δ^(-e)) := by ring
          _ = _ := by rw [←Real.rpow_add hδ]; congr 1 <;> ring
      _ ≤ δ^(-(u/2))*δ^(u-e) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by rw [←Real.rpow_add hδ]; congr 1; unfold e; ring
  have hCover (r : ℝ) (hr : ζ≤r) : ζ^u*r^(-α)≤(renBSGBallNum r (S:Set ℝ):ℝ) := by
    have hr0 : 0<r := hζ.trans_le hr
    by_cases hr1 : r≤1
    · have hhC := renSliceScalar_shifted_cover_mass A B w hB hw b r (C*L*r^α)
        hr0.le (by positivity) (fun c=>hF' c r hr hr1)
      have hden : 0<D*C*L*r^α := by positivity
      apply (le_of_mul_le_mul_right _ hden)
      calc
        _ = ζ^u*D*C*L := by
          rw [Real.rpow_neg hr0.le]
          field_simp <;> ring
        _ ≤ δ^e := hAbsorb
        _ = (δ^e/D)*D := by field_simp
        _ ≤ (∑ a∈B,w a)*D := mul_le_mul_of_nonneg_right hMassB hD.le
        _ ≤ ((C*L*r^α)*(renBSGBallNum r (S:Set ℝ):ℝ))*D := mul_le_mul_of_nonneg_right hhC hD.le
        _ = _ := by ring
    · have hOne : (1:ℝ)≤(renBSGBallNum r (S:Set ℝ):ℝ) := by
        have hh : renBSGFiniteBallCover r (S:Set ℝ) S := fun x hx=>⟨x,hx,by simpa using hr0.le⟩
        exact_mod_cast renBSGBallNum_pos (S:Set ℝ) (by exact_mod_cast hSn) ⟨S,hh⟩
      exact (mul_le_mul (Real.rpow_le_one hζ.le hζ1 hu.le)
        (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hr1) (by linarith))
        (Real.rpow_nonneg hr0.le _) (by norm_num)).trans (by simpa using hOne)
  have hvζ : |v|≤ζ^θ := by
    apply hv.trans
    have hsmall' := hSmall₂ δ hδ (hδ0.trans ((min_le_right _ _).trans (min_le_left _ _)))
    unfold ζ
    rw [Real.div_rpow hδ.le hM0.le]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hM0 _)).mpr
    calc
      _ ≤ δ^τ*δ^(-θ) := mul_le_mul_of_nonneg_left hsmall' (by positivity)
      _ = δ^θ := by rw [←Real.rpow_add hδ]; congr 1; unfold θ; ring
  obtain ⟨z,hz,herr⟩ := hFat ζ hζ hζd S hSn hSr hCover v hvζ
  refine ⟨z,renHe_generated_stage_sub (insert 1 (A:Set ℝ)) (S:Set ℝ) 2 hSgen j hz,?_⟩
  exact (mul_le_mul_of_nonneg_right herr hM0.le).trans_eq (by unfold ζ; field_simp)

end
end Falconer
