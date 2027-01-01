import Falconer.RadialActualProfileUpper

/-! At the actual selected contacts, every retained witness in the
original labelled class has the conditional Frostman estimates needed
on the three intervals. Errors are explicit, and the fixed-size mesh
loss is paid once in each conditional estimate. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}

def radialFixedLabelClass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (lam : ℝ) (N K : ℕ) (ref : List (Fin d → Bool)) : Set (Fin d → ℝ) :=
  let R := (2:ℝ)^N
  let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
  let depths := radialFixedDepthMesh N K
  C.radialOriginalClass μ R lam depths P (C.radialOriginalLabel μ R lam depths ref)

def radialFixedLabelDensityBad (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (lam : ℝ) (N K : ℕ) : Set (Fin d → ℝ) :=
  let R := (2:ℝ)^N
  let ε := ENNReal.ofReal (R^(-lam))
  let P := C.radialRetainedLeaves μ ε N
  let depths := radialFixedDepthMesh N K
  let S := P.image (C.radialOriginalLabel μ R lam depths)
  C.radialClassDensityBad μ S (C.radialOriginalClass μ R lam depths P) ε N

/-- The conditional source law remains the entire original class in a
parent. A bound on the original representative's envelope difference
transfers to the class law with total fixed mesh error 9λ. -/
theorem radialFixedLabelClass_ball_of_slope (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0 < lam) (N K : ℕ) (hN : 0 < N) (hK : 0 < K)
    (hgap : (d:ℝ)*(1/(K:ℝ)+1/(N:ℝ)) ≤ lam)
    (ref : List (Fin d → Bool))
    (href : ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N)
    (parent : List (Fin d → Bool)) (hparent : parent.length = i)
    (x : Fin d → ℝ) (hxQ : x ∈ (C.descend parent).carrier)
    (hx : x ∈ C.radialFixedLabelClass μ lam N K ref)
    (hgood : x ∉ C.radialFixedLabelDensityBad μ lam N K)
    (z : Fin d → ℝ) (r : ℝ) (hr : r ≤ C.side / 2^j)
    (e₀ : ℝ)
    (hslope : let m : ℕ → ℝ := fun k => dyadicAncestryEnvelope N (d:ℝ) (fun l => ancestryLogMass ((2:ℝ)^N) (C.radialAncestorMass μ ref l)) ((k:ℝ)/N)
              m i-m j ≤ e₀) :
    radialActualParentLaw μ (C.radialFixedLabelClass μ lam N K ref)
      (C.descend parent).carrier (closedBall z r) ≤
        (7^d:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(e₀+9*lam)) := by
  have h := C.radialRetainedLabel_conditional_ball μ hroot lam hlam.le N hN lam
    (1/(K:ℝ)+1/(N:ℝ)) hlam (radialFixedDepthMesh N K)
    (radialFixedDepthMesh_bracket N K hN hK) ref href i j hij hj
    parent hparent x hxQ hx hgood z r hr
  dsimp only at h hslope
  apply h.trans
  apply mul_le_mul_left'
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le (one_lt_pow₀ (by norm_num) hN.ne').le
  linarith [hgap,hslope]

/-- Uniform contact law at one resolution, covering every actual
parent occupied by a retained witness. The representative is selected
from the original labels, but conditional measures count the full
unpruned class. The contact scales and margins are the actual ones
from the Frostman representative. -/
theorem radialFixedLabelClass_actual_contact_bounds (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    {lam : ℝ} (hlam : 0 < lam) (N K : ℕ) (hN : 0 < N) (hK : 0 < K)
    (hgap : (d:ℝ)*(1/(K:ℝ)+1/(N:ℝ)) ≤ lam)
    (ref : List (Fin d → Bool))
    (href : ref ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (hq : 0 ≤ q) (hqt : q < t) (hts : t < s) (hsd : s ≤ d)
    (herr : err ≤ (s-t)/4)
    (hF : ∀ i ≤ N, C.radialAncestorMass μ ref i ≤ ((2:ℝ)^N)^(err-s*((i:ℝ)/N)))
    (hmesh : 1/(N:ℝ) ≤ radialContactH s t q d) :
    let a := radialContactA s t d
    let h := radialContactH s t q d
    let R := (2:ℝ)^N
    let G := C.radialFixedLabelClass μ lam N K ref
    let Bad := C.radialFixedLabelDensityBad μ lam N K
    ∃ j k : ℕ, j < k ∧ k ≤ N ∧
      a-1/(N:ℝ) < (j:ℝ)/N ∧
      h-1/(N:ℝ) < (k:ℝ)/N-(j:ℝ)/N ∧
      a/2-2/(N:ℝ) < 2*((j:ℝ)/N)-(k:ℝ)/N ∧
      3*a/2 ≤ 1-(k:ℝ)/N ∧
      (∀ u ≤ j, ∀ (parent : List (Fin d → Bool)), parent.length = 0 →
        ∀ x ∈ (C.descend parent).carrier, x ∈ G → x ∉ Bad →
        ∀ z r, r ≤ C.side / 2^u →
          radialActualParentLaw μ G (C.descend parent).carrier (closedBall z r) ≤
            (7^d:ℕ)*ENNReal.ofReal (R^(-q*((u:ℝ)/N)+err+10*lam))) ∧
      (∀ u, j ≤ u → u ≤ N → ∀ (parent : List (Fin d → Bool)), parent.length = j →
        ∀ x ∈ (C.descend parent).carrier, x ∈ G → x ∉ Bad →
        ∀ z r, r ≤ C.side / 2^u →
          radialActualParentLaw μ G (C.descend parent).carrier (closedBall z r) ≤
            (7^d:ℕ)*ENNReal.ofReal (R^(-t*((u:ℝ)/N-(j:ℝ)/N)+t/N+11*lam))) ∧
      (∀ u, k ≤ u → u ≤ N → ∀ (parent : List (Fin d → Bool)), parent.length = k →
        ∀ x ∈ (C.descend parent).carrier, x ∈ G → x ∉ Bad →
        ∀ z r, r ≤ C.side / 2^u →
          radialActualParentLaw μ G (C.descend parent).carrier (closedBall z r) ≤
            (7^d:ℕ)*ENNReal.ofReal (R^(-q*((u:ℝ)/N-(k:ℝ)/N)+q/N+11*lam))) := by
  obtain ⟨j,k,hjk,hkN,hA,hB,hAB,hB1,hfirst,hmid,hlast⟩ :=
    C.radialRetainedLeaves_envelope_contacts μ hroot lam hlam.le N hN ref href
      s t q err hq hqt hts hsd herr hF hmesh
  dsimp only at *
  refine ⟨j,k,hjk,hkN,hA,hB,hAB,hB1,?_,?_,?_⟩
  · intro u hu parent hparent x hxQ hx hgood z r hr
    have hh := C.radialFixedLabelClass_ball_of_slope μ hroot hlam N K hN hK hgap ref href
      0 u (Nat.zero_le u) (hu.trans (hjk.le.trans hkN)) parent hparent x hxQ hx hgood z r hr
      (-q*((u:ℝ)/N)+err+lam) (hfirst u hu)
    convert hh using 4 <;> ring
  · intro u hju huN parent hparent x hxQ hx hgood z r hr
    have hh := C.radialFixedLabelClass_ball_of_slope μ hroot hlam N K hN hK hgap ref href
      j u hju huN parent hparent x hxQ hx hgood z r hr
      (-t*((u:ℝ)/N-(j:ℝ)/N)+t/N+2*lam) (hmid u hju huN)
    convert hh using 4 <;> ring
  · intro u hku huN parent hparent x hxQ hx hgood z r hr
    have hh := C.radialFixedLabelClass_ball_of_slope μ hroot hlam N K hN hK hgap ref href
      k u hku huN parent hparent x hxQ hx hgood z r hr
      (-q*((u:ℝ)/N-(k:ℝ)/N)+q/N+2*lam) (hlast u hku huN)
    convert hh using 4 <;> ring

end
end FrostmanCube
end Falconer
