import Falconer.RenNetOccupancy
import Falconer.RenSamplingScale

/-! Specialize the fixed factorial moment to actual tagged geometric tests.
A direction draw can select only cap/plane tags, and a point draw only
the ball tag. The count is over the same finite product experiment. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
set_option linter.unusedSectionVars false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (H →L[ℝ] H)] [BorelSpace (H →L[ℝ] H)]

def renRawTest (R : ℝ) (m : ℕ) (tag : Fin 3) (r : ℝ) (B : Set H) : Prop :=
  if tag = 0 then ∃ c ∈ closedBall (0:H) R, B = closedBall c r
  else if tag = 1 then ∃ c ∈ sphere (0:H) 1, B = sphere (0:H) 1 ∩ closedBall c r
  else ∃ P ∈ renPlaneOperators (H := H) m,
    B = sphere (0:H) 1 ∩ {x | ‖x-P x‖ ≤ r}

theorem renTestShape_raw (R : ℝ) (m : ℕ) (tag : Fin 3) (j : ℕ) (B : Set H)
    (h : renTestShape R m tag j B) :
    renRawTest R m tag (2*renDepthRadius j) B := by
  unfold renTestShape at h
  unfold renRawTest
  split_ifs at * <;> simpa [renBallTest,renCapTest,renPlaneTest] using h

def renNetBad (R : ℝ) (m N : ℕ) (tags : Finset (Fin 3)) (b : Fin 3 → ℝ)
    (A : ℝ) {n : ℕ} : Set (Fin n → H) :=
  {x | ∃ t ∈ tags, ∃ r : ℝ, renDepthRadius N ≤ r ∧ r ≤ 1 ∧
    ∃ B : Set H, renRawTest R m t r B ∧
      A*2^(b t)*r^(b t) < (renSampleOccupancy B x : ℝ)}

/-- One fixed moment at a dyadic mesh, for the actual law and geometric
test family, including the all-radius transfer on precisely the selected tags.
The prefactor in the mass assumption is evaluated at the true test radius
(up to 2), not at its dyadic half-width. -/
theorem ren_actual_net_sample
    (μH : Measure H) [μH.IsAddHaarMeasure]
    (μP : Measure (H →L[ℝ] H)) [μP.IsAddHaarMeasure]
    (μ : Measure H) [IsProbabilityMeasure μ]
    (N m : ℕ) (R a u C : ℝ) (tags : Finset (Fin 3)) (b : Fin 3 → ℝ)
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hb : ∀ t ∈ tags, 0 ≤ b t ∧ b t ≤ a)
    (J : ℕ) (hJ : (2:ℝ)*J ≤ ((renDepthRadius N)⁻¹)^(4*u))
    (hμ : ∀ t ∈ tags, ∀ r : ℝ, renDepthRadius N ≤ r → r ≤ 2 →
      ∀ B : Set H, renRawTest R m t r B →
      μ B ≤ ENNReal.ofReal (C*((renDepthRadius N)⁻¹)^(2*u)*r^(b t))) :
    let Q := (renDepthRadius N)⁻¹
    let n := ⌈Q^a⌉₊
    let d := Module.finrank ℝ H
    let p := Module.finrank ℝ (H →L[ℝ] H)
    let Cnet := 3*((2*R+1)^d+3^d+3^p)
    let D := (max d p+1 : ℕ)
    Measure.pi (fun _ : Fin n => μ)
      (renNetBad R m N tags b (2*Q^(4*u)*n)) ≤
      ENNReal.ofReal ((Cnet*Q^(D:ℝ))*(2*(C*2^a)*Q^(-2*u))^J) := by
  classical
  dsimp
  let δ := renDepthRadius N
  let Q := δ⁻¹
  let n := ⌈Q^a⌉₊
  let d := Module.finrank ℝ H
  let p := Module.finrank ℝ (H →L[ℝ] H)
  let Cnet := 3*((2*R+1)^d+3^d+3^p)
  let D := max d p+1
  have hδ : 0 < δ := renDepthRadius_pos _
  have hδ1 : δ ≤ 1 := by
    have h := renDepthRadius_anti (show 0 ≤ N by omega)
    simpa [δ,renDepthRadius] using h
  have hQ : 1 ≤ Q := (one_le_inv₀ hδ).mpr hδ1
  obtain ⟨F,hF,hclass,hball,hcap,hplane⟩ := ren_all_dyadic_test_net μH μP N m R hR
  let L := (renTaggedTests F R m).filter fun t => t.1 ∈ tags
  let I := ↥L
  have hmem (i : I) : i.1 ∈ renTaggedTests F R m ∧ i.1.1 ∈ tags :=
    Finset.mem_filter.mp i.2
  have hbase (i : I) : (i.1.2.1,i.1.2.2) ∈ F ∧ renTestShape R m i.1.1 i.1.2.1 i.1.2.2 :=
    (renTaggedTests_mem F R m _ _ _).mp (hmem i).1
  have hj (i : I) : i.1.2.1 ≤ N := (hclass _ (hbase i).1).1
  let S (i : I) := i.1.2.2
  let ρ (i : I) := renDepthRadius i.1.2.1
  let β (i : I) := b i.1.1
  have hρ (i : I) : Q⁻¹ ≤ ρ i := by
    dsimp [Q,ρ,δ]
    rw [inv_inv]
    exact renDepthRadius_anti (hj i)
  have hρ1 (i : I) : ρ i ≤ 1 := by
    have h := renDepthRadius_anti (show 0 ≤ i.1.2.1 by omega)
    simpa [ρ,renDepthRadius] using h
  have hmass (i : I) : μ (S i) ≤ ENNReal.ofReal ((C*2^a)*Q^(2*u)*(ρ i)^β i) := by
    have hr : δ ≤ 2*ρ i := by
      have h := hρ i
      simp only [Q,inv_inv] at h
      linarith
    have hm := hμ i.1.1 (hmem i).2 (2*ρ i) hr (by linarith [hρ1 i]) (S i)
      (renTestShape_raw R m _ _ _ (hbase i).2)
    apply hm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (renDepthRadius_pos _).le]
    have hρpos : 0 < ρ i := renDepthRadius_pos _
    have hQpos : 0 < Q := zero_lt_one.trans_le hQ
    have he : (2:ℝ)^β i ≤ 2^a := Real.rpow_le_rpow_of_exponent_le (by norm_num) ((hb _ (hmem i).2).2)
    calc
      _ = C*Q^(2*u)*(ρ i)^β i*2^β i := by ring
      _ ≤ C*Q^(2*u)*(ρ i)^β i*2^a := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have hn : (Fintype.card I : ℝ) ≤ Cnet*Q^(D:ℝ) := by
    have hcard : L.card ≤ 3*F.card := (Finset.card_filter_le _ _).trans (renTaggedTests_card F R m)
    have hpoly := ren_simultaneous_polynomial_bound d p hR hδ hδ1
    rw [Fintype.card_coe,Real.rpow_natCast]
    calc
      (L.card:ℝ) ≤ 3*(F.card:ℝ) := by exact_mod_cast hcard
      _ ≤ 3*(((2*R+1)^d+3^d+3^p)*Q^D) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hF.trans hpoly
      _ = _ := by dsimp [Cnet]; ring
  have hsample := ren_sampling_scale μ hQ ha hu (show 0 ≤ C*2^a by positivity) hJ S ρ β
    (fun i => renTaggedTests_measurable F R m _ (hmem i).1) hρ
    (fun i => hb _ (hmem i).2) hmass hn
  have hsub : renNetBad R m N tags b (2*Q^(4*u)*n) ⊆
      {x : Fin n → H | ∃ i : I, ⌈Q^(4*u)*(n:ℝ)*ρ i^β i⌉₊ ≤ renSampleOccupancy (S i) x} := by
    intro x hx
    by_contra hgood
    have hocc (t : Fin 3) (j : ℕ) (B : Set H)
        (ht : t ∈ tags) (hB : (t,(j,B)) ∈ renTaggedTests F R m) :
        (renSampleOccupancy B x : ℝ) ≤ (2*Q^(4*u)*n)* (renDepthRadius j)^(b t) := by
      let i : I := ⟨(t,(j,B)),Finset.mem_filter.mpr ⟨hB,ht⟩⟩
      have hh : renSampleOccupancy B x < ⌈Q^(4*u)*(n:ℝ)*(renDepthRadius j)^(b t)⌉₊ :=
        lt_of_not_ge (fun hh => hgood ⟨i,hh⟩)
      have hi := ren_sample_radius hQ (hb t ht).1 (hb t ht).2 (hρ i)
      have hu' := (ren_sampling_threshold hQ hu hi hJ).2.2
      exact (by exact_mod_cast hh.le : (renSampleOccupancy B x : ℝ) ≤ (⌈Q^(4*u)*(n:ℝ)*(renDepthRadius j)^(b t)⌉₊:ℝ)).trans hu'
    obtain ⟨t,ht,r,hr,hr',B,hshape,hbad⟩ := hx
    have hb0 := (hb t ht).1
    have hA : 0 ≤ 2*Q^(4*u)*(n:ℝ) := by positivity
    have hr0 : 0 ≤ r := hδ.le.trans hr
    unfold renRawTest at hshape
    split_ifs at hshape with h0 h1
    · subst t
      obtain ⟨c,hc,rfl⟩ := hshape
      obtain ⟨j,B,hB,_,hhi,hsub,y,hy,hEq⟩ := hball c hc r hr hr'
      have htag := (renTaggedTests_mem F R m 0 j B).mpr ⟨hB,by simp only [renTestShape,if_pos rfl]; exact ⟨y,hy,hEq⟩⟩
      exact (not_lt_of_ge (renSampleOccupancy_transfer hsub x hA hb0 (renDepthRadius_pos _).le hr0 hhi (hocc _ _ _ ht htag))) hbad
    · subst t
      obtain ⟨c,hc,rfl⟩ := hshape
      obtain ⟨j,B,hB,_,hhi,hsub,y,hy,hEq⟩ := hcap c hc r hr hr'
      have htag := (renTaggedTests_mem F R m 1 j B).mpr ⟨hB,by simp only [renTestShape,if_neg (show (1:Fin 3) ≠ 0 by decide),if_pos rfl]; exact ⟨y,hy,hEq⟩⟩
      exact (not_lt_of_ge (renSampleOccupancy_transfer hsub x hA hb0 (renDepthRadius_pos _).le hr0 hhi (hocc _ _ _ ht htag))) hbad
    · obtain ⟨P,hP,rfl⟩ := hshape
      obtain ⟨W,hW,rfl⟩ := hP
      obtain ⟨j,B,hB,_,hhi,hsub,Q',hQ',hEq⟩ := hplane W hW r hr hr'
      have htag := (renTaggedTests_mem F R m t j B).mpr ⟨hB,by simp only [renTestShape,if_neg h0,if_neg h1]; exact ⟨Q',hQ',hEq⟩⟩
      exact (not_lt_of_ge (renSampleOccupancy_transfer hsub x hA hb0 (renDepthRadius_pos _).le hr0 hhi (hocc _ _ _ ht htag))) hbad

  exact (measure_mono hsub).trans hsample

end
end Falconer
