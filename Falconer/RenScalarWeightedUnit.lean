import Falconer.RenScalarWeightedLocalized

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

/-- The normalized finite support carries exactly the pushforward of
the original restricted mass. Neither endpoints nor masses are
invented. -/
theorem renSliceScalar_pushforward
    (B : Finset ℝ) (w : ℝ → ℝ) {u D M : ℝ} (hD : 0<D)
    (hM : 0<M) (hweight : ∀ x∈B,0≤w x) (hsum : ∑ x∈B,w x=M) :
    let f := fun x : ℝ => (x-u)/D
    let B' := B.image f
    let w' := fun y : ℝ => w (u+D*y)/M
    (∀ y∈B',0≤w' y) ∧ (∑ y∈B',w' y)=1 ∧
    ∀ c t : ℝ, renSliceScalarMass B' w' c t =
      renSliceScalarMass B (fun x => w x/M) (u+D*c) (D*t) := by
  dsimp only
  let f := fun x : ℝ => (x-u)/D
  let w' := fun y : ℝ => w (u+D*y)/M
  have hf : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    have H := (div_left_inj' hD.ne').mp he
    linarith
  have hback (x : ℝ) : u+D*f x=x := by dsimp [f]; field_simp [hD.ne'] <;> ring
  have hfw (x : ℝ) : w' (f x)=w x/M := by dsimp [w']; rw [hback]
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    change 0≤w' (f x)
    rw [hfw]
    exact div_nonneg (hweight x hx) hM.le
  · change ∑ y∈B.image f,w' y=1
    rw [Finset.sum_image (fun x _ y _ hxy => hf hxy)]
    simp_rw [hfw]
    rw [← Finset.sum_div,hsum,div_self hM.ne']
  · intro c t
    have he (x : ℝ) : |f x-c|≤t ↔ |x-(u+D*c)|≤D*t := by
      have hh : f x-c=(x-(u+D*c))/D := by dsimp [f]; field_simp [hD.ne'] <;> ring
      rw [hh,abs_div,abs_of_pos hD,div_le_iff₀ hD,mul_comm t D]
    have hfilter :
        (B.image f).filter (fun y => |y-c|≤t) =
        (B.filter (fun x => |x-(u+D*c)|≤D*t)).image f := by
      ext y
      simp only [Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hx'⟩
        exact ⟨x,⟨hx,(he x).mp hx'⟩,rfl⟩
      · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,(he x).mpr hx'⟩
    change ∑ y∈(B.image f).filter (fun y => |y-c|≤t),w' y =
      ∑ x∈B.filter (fun x => |x-(u+D*c)|≤D*t),w x/M
    rw [hfilter,Finset.sum_image (fun x _ y _ hxy => hf hxy)]
    simp_rw [hfw]

/-- Actual normalization to the unit interval with a scale-independent
Frostman constant: the remaining fine resolution is δ/D. -/
theorem renSliceScalar_unit_localized (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A,0≤w x) (ht : ∑ x∈A,w x=1)
    {δ α C L : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/4) (hα : 0<α)
    (hC : 0<C) (hL : 0≤L) (hA : ∀ x∈A,|x|≤L)
    (hF : ∀ c r, δ≤r → r≤1 → renSliceScalarMass A w c r ≤ C*r^(2*α))
    (hsmall : δ^α<1/(4*C*(4*L+2))) :
    ∃ (B : Finset ℝ) (u D M : ℝ),
      B⊆A ∧ u∈B ∧ u+D∈B ∧ δ<D ∧ D≤1/2 ∧ 0<M ∧
      1/(4*C*(4*L+2))≤D^α ∧
      (let B' := B.image (fun x => (x-u)/D)
       let w' := fun y => w (u+D*y)/M
       0∈B' ∧ 1∈B' ∧ (∀ y∈B',0≤y ∧ y≤1) ∧
       (∀ y∈B',0≤w' y) ∧ (∑ y∈B',w' y)=1 ∧
       ∀ c ρ, δ/D≤ρ → ρ≤1 → renSliceScalarMass B' w' c ρ ≤ 2*(2*ρ)^α) := by
  obtain ⟨B,u,v,r,M,hB,hu,hv,hspan,hM,hsum,hrδ,hr1,hδD,hDr,hDpow,hrel⟩ :=
    renSliceScalar_localized A w hw ht hδ hδ1 hα hC hL hA hF hsmall
  let D := v-u
  have hD : 0<D := hδ.trans hδD
  have hr : 0<r := hδ.trans_le hrδ
  let f := fun x : ℝ => (x-u)/D
  let B' := B.image f
  let w' := fun y : ℝ => w (u+D*y)/M
  obtain ⟨hw',ht',hmass⟩ :=
    renSliceScalar_pushforward B w hD hM (fun x hx => hw x (hB hx)) hsum
  refine ⟨B,u,D,M,hB,hu,?_,hδD,by dsimp [D]; linarith,hM,hDpow,?_,?_,?_,hw',ht',?_⟩
  · change u+(v-u)∈B
    simpa using hv
  · exact Finset.mem_image.mpr ⟨u,hu,by simp [f]⟩
  · exact Finset.mem_image.mpr ⟨v,hv,by dsimp [f,D]; exact div_self hD.ne'⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨div_nonneg (sub_nonneg.mpr (hspan x hx).1) hD.le,
      (div_le_one hD).mpr (sub_le_sub_right (hspan x hx).2 _)⟩
  · intro c ρ hρ hρ1
    have hρpos : 0<ρ := (div_pos hδ hD).trans_le hρ
    have hscale : δ≤D*ρ := by rw [mul_comm]; exact (div_le_iff₀ hD).mp hρ
    by_cases hsmallρ : D*ρ≤r
    · rw [hmass]
      apply (hrel _ _ hscale hsmallρ).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow (by positivity) _ hα.le
      apply (div_le_iff₀ hr).mpr
      calc
        _ ≤ (2*r)*ρ := mul_le_mul_of_nonneg_right (show D≤2*r from hDr) hρpos.le
        _ = _ := by ring
    · have h₂ : 1≤2*ρ := by
        have H := mul_le_mul_of_nonneg_right (show D≤2*r from hDr) hρpos.le
        have H' : r < D*ρ := lt_of_not_ge hsmallρ
        apply le_of_mul_le_mul_right _ hr
        calc
          _ = r := one_mul _
          _ ≤ D*ρ := H'.le
          _ ≤ (2*r)*ρ := H
          _ = _ := by ring
      have htot := renSliceScalarMass_le_total B' w' hw' c ρ
      rw [ht'] at htot
      exact htot.trans (by linarith [Real.one_le_rpow h₂ hα.le])

end
end Falconer
