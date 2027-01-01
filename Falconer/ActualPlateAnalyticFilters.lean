import Falconer.PlateAmbientFamily
import Falconer.RadialActualBootstrap
import Falconer.RadialFamilyBootstrap

open Set MeasureTheory Filter Metric
open scoped ENNReal symmDiff
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The actual coarse rectangle decomposition is disjoint, not merely
a union by abstract rectangles. Each source grid cell is a unique
half-open cell at the actual coarse depth. -/
theorem plateAmbientCoarse_disjoint_rectangles
    (C D : FrostmanCube d) (coord : E≃L[ℝ] (Fin d→ℝ))
    (G : ℕ→Finset (PlateAddr d×PlateAddr d)) (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1)
    (hG : ∀ j,plateDepth j (G j)) (N : ℕ) :
    ∃ I : Finset (PlateAddr d), (I.card:ℝ)≤(2:ℝ)^((d:ℝ)*ω*N) ∧
      ∃ A B : PlateAddr d→Set E, (∀ i∈I,MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
        (∀ i∈I,∀ j∈I,i≠j→Disjoint (A i×ˢB i) (A j×ˢB j)) ∧
        plateAmbientCoarse C D coord G ω N=⋃ i∈I,A i×ˢB i := by
  let I := (G (plateCoarseDepth ω N)).image Prod.fst
  let A (a:PlateAddr d) := coord⁻¹' (C.descend a).carrier
  let B (a:PlateAddr d) := coord⁻¹' plateRowSet D (G (plateCoarseDepth ω N)) a
  have hc := plateCoarseSet_row_count G ω hω hω1 hG N
  have he : plateCoarseSet C D G ω N=⋃ a∈I,(C.descend a).carrier×ˢ
      plateRowSet D (G (plateCoarseDepth ω N)) a :=
    plateTable_row_repr C D _ _ (fun p hp=>Finset.mem_image_of_mem _ hp)
  refine ⟨I,hc,A,B,?_,?_,?_⟩
  · intro a ha
    have hA : (C.descend a).carrier=⋂ i : Fin d,
        (fun x : Fin d→ℝ=>x i)⁻¹'Ico ((C.descend a).origin i)
          ((C.descend a).origin i+(C.descend a).side) := by
      ext x
      simp [carrier]
    exact ⟨coord.continuous.measurable (hA ▸ MeasurableSet.iInter
      (fun i=> (measurable_pi_apply i) measurableSet_Ico)),
      coord.continuous.measurable (plateRowSet_measurable D _ a)⟩
  · intro a ha a' ha' hne
    obtain ⟨p,hp,hpa⟩ := Finset.mem_image.mp ha
    obtain ⟨p',hp',hpa'⟩ := Finset.mem_image.mp ha'
    have hl : a.length=a'.length := by
      rw [←hpa,←hpa']
      exact (hG _ _ hp).1.trans (hG _ _ hp').1.symm
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hne (C.descend_eq_of_mem a a' hl hx.1 hx'.1)
  · ext p
    simp only [plateAmbientCoarse,he,mem_preimage,mem_iUnion,mem_prod,Prod.map,A,B]

/-- Combine the fixed positive plate limit with exact disjoint
original rectangles and uniform finite-scale radial preparation.
This is the exact geometric filter/approximation input for analytic
distance transfer; no cap estimate is supplied anew. -/
theorem plateAmbientFamily_analytic_filters
    (C D : FrostmanCube d) (coord : E≃L[ℝ] (Fin d→ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E→E) (R : Set (E×E)) (k : ℕ) {ω b τ ξ σ : ℝ}
    (hω : 0≤ω) (hω1 : ω≤1) (hξ : (d:ℝ)*ω≤ξ) (hσ : 0<σ)
    (Fam : PlateAmbientFamily C D coord μ ν Log R k ω b)
    (hcap : radialAvailableFamily (μ.prod ν)
      (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log))
      Fam.ΓN τ) :
    ∃ I : ℕ→Finset (PlateAddr d), ∃ A B : ℕ→PlateAddr d→Set E,
      (∀ N,(I N).card≤((2:ℝ)^N)^ξ) ∧
      (∀ N i,i∈I N→MeasurableSet (A N i) ∧ MeasurableSet (B N i)) ∧
      (∀ N i,i∈I N→∀ j,j∈I N→i≠j→Disjoint (A N i×ˢB N i) (A N j×ˢB N j)) ∧
      (∀ N,Fam.ΓN N=⋃ i∈I N,A N i×ˢB N i) ∧
      ∃ S : ℕ→Set (E×E), ∃ c : ℝ, 0<c ∧ ∃ K : ℝ≥0∞, K<⊤ ∧ ∃ N₀ : ℕ,
        MeasurableSet Fam.Γ ∧ 0<(μ.prod ν) Fam.Γ ∧
        (∀ N,MeasurableSet (S N) ∧ S N⊆Fam.ΓN N) ∧
        (∀ N≥N₀,
          (μ.prod ν) (Fam.Γ∆Fam.ΓN N)+(μ.prod ν) (Fam.ΓN N\S N)≤
            K*ENNReal.ofReal (((2:ℝ)^N)^(-c)) ∧
          radialCapEstimate
            (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log))
            (S N) τ σ N) := by
  classical
  have hr N := plateAmbientCoarse_disjoint_rectangles C D coord Fam.grid ω hω hω1 Fam.depth N
  choose I hI A B hAB hdis he using hr
  refine ⟨I,A,B,?_,hAB,?_,?_,?_⟩
  · intro N
    refine (hI N).trans ?_
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg (α:=ℝ) N)])
  · intro N i hi j hj hij
    exact hdis N i hi j hj hij
  · intro N
    rw [Fam.ΓN_exact N,he N]
  · obtain ⟨Kc,ρ,Nc,hKc,hρ,hc⟩ := hcap σ hσ
    have hS (N:ℕ) : ∃ S : Set (E×E), MeasurableSet S ∧ S⊆Fam.ΓN N ∧
        (Nc≤N→(μ.prod ν) (Fam.ΓN N\S)≤Kc*ρ^N ∧ radialCapEstimate
          (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) S τ σ N) := by
      by_cases hn : Nc≤N
      · obtain ⟨S,hSm,hSs,hSl,hSc⟩ := hc N hn
        exact ⟨S,hSm,hSs,fun _=>⟨hSl,hSc⟩⟩
      · exact ⟨∅,MeasurableSet.empty,empty_subset _,fun h=>(hn h).elim⟩
    choose S hSm hSs hSb using hS
    let r := max ρ (ENNReal.ofReal ((2:ℝ)^(-Fam.tail_exp)))
    have hr0 : 0<r := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (le_max_right _ _)
    have hr1 : r<1 := max_lt hρ (by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos Fam.tail_exp_pos)))
    have hrfinite : r≠⊤ := ne_top_of_lt hr1
    have hrR0 : 0<r.toReal := ENNReal.toReal_pos hr0.ne' hrfinite
    have hrR1 : r.toReal<1 := by
      exact (ENNReal.toReal_lt_toReal hrfinite ENNReal.one_ne_top).mpr hr1
    let c := -Real.log r.toReal/Real.log 2
    have hcpos : 0<c := by
      dsimp [c]
      exact div_pos (neg_pos.mpr (Real.log_neg hrR0 hrR1)) (Real.log_pos (by norm_num))
    have heq : r=ENNReal.ofReal ((2:ℝ)^(-c)) := by
      have he : (2:ℝ)^(-c)=r.toReal := by
        rw [Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ))]
        dsimp [c]
        rw [show Real.log 2 * -(-Real.log r.toReal/Real.log 2)=Real.log r.toReal by
          field_simp [(ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))] <;> ring,
          Real.exp_log hrR0]
      rw [he,ENNReal.ofReal_toReal hrfinite]
    have hrpow (N:ℕ) : r^N=ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
      rw [heq,←ENNReal.ofReal_pow (by positivity),←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
      congr 2
      ring
    refine ⟨S,c,hcpos,Fam.tail_const+Kc,ENNReal.add_lt_top.mpr ⟨Fam.tail_const_fin,hKc⟩,
      max Fam.tail_depth Nc,Fam.measurable_limit,Fam.positive_limit,fun N=>⟨hSm N,hSs N⟩,?_⟩
    intro N hN
    have ht := Fam.tail N ((le_max_left _ _).trans hN)
    have hs := hSb N ((le_max_right _ _).trans hN)
    have hsym : Fam.Γ∆Fam.ΓN N=Fam.ΓN N\Fam.Γ := by
      rw [symmDiff_def,Set.diff_eq_empty.mpr (Fam.subset_N N)]
      simp
    have htailpow : ENNReal.ofReal ((plateScale N)^Fam.tail_exp)≤r^N := by
      have hh : (plateScale N)^Fam.tail_exp=((2:ℝ)^(-Fam.tail_exp))^N := by
        unfold plateScale
        rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        congr 1
        ring
      rw [hh,ENNReal.ofReal_pow (by positivity)]
      exact pow_le_pow_left' (le_max_right _ _) _
    refine ⟨?_,hs.2⟩
    rw [hsym]
    calc
      _ ≤ Fam.tail_const*r^N+Kc*r^N :=
        add_le_add (ht.trans (mul_le_mul_left' htailpow _))
          (hs.1.trans (mul_le_mul_left' (pow_le_pow_left' (le_max_left _ _) _) _))
      _ = _ := by rw [←add_mul,hrpow]

end
end FrostmanCube
end Falconer
