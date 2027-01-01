import Falconer.ActualLiteralFarNumeric
import Falconer.ActualLiteralFarLargest
import Falconer.ActualLiteralFarUnbalancedBoth
import Falconer.ActualLiteralFarErrNumeric
import Falconer.ActualLiteralFarStationaryPair

open Set MeasureTheory Metric
open scoped ContDiff BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {I J : Type} [Fintype I] [Fintype J]

/-- Exact per-band consequences of a fixed stationary family for the
same original physical law. Comparable pairs both expand at the
current derivative budget; the noncomparable pair expands only
its larger distance. The dyadic scale guarantees uniform small
error and radial contraction. -/
theorem actualFar_band_actual_pointwise
    (n Jstat Jrad : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ C≥(0:ℝ),∀ (N s l a j v : ℕ) (hN : 0<N) (hs : 1≤s)
      (haj : a≤j) (hsep : actualFarBandChildDepth a j+2*max l (10*s)≤v)
      (Φ : E×E→ℝ) (hΦ : Measurable Φ) (D : E×E→ℝ)
      (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
      (hmb₁ : ∀ x (w:DirectionSphere E),‖b₁ (x,w)‖≤1)
      (hmb₂ : ∀ x (w:DirectionSphere E),‖b₂ (x,w)‖≤1)
      (α : Measure (DirectionSphere E)) [IsFiniteMeasure α]
      (p : (E×E)×(E×E)) (hp : p∈actualFarDyadicBand j)
      (c S B U T : ℝ) (hc : (2:ℝ)^(-(s:ℝ))≤c) (hS : 1≤S) (hB : 0≤B) (hT : 0≤T)
      (hU : 4*max 1 U≤(2:ℝ)^(19*s))
      (hscale : S≤(2:ℝ)^s*directionTestScale ((2:ℝ)^N) ((s:ℝ)/N) l)
      (hD₁ : 4*c*dist p.1.1 p.1.2≤D p.1) (hD₂ : 4*c*dist p.2.1 p.2.2≤D p.2)
      (hphase₁ : ∀ w:DirectionSphere E,|Φ (w,p.1.1)-Φ (w,p.1.2)|≤D p.1)
      (hphase₂ : ∀ w:DirectionSphere E,|Φ (w,p.2.1)-Φ (w,p.2.2)|≤D p.2)
      (a₁ : I→ℂ) (a₂ : J→ℂ) (s₁ : I→ℝ) (s₂ : J→ℝ)
      (ha₁ : ∀ k,‖a₁ k‖≤B*S^(ord₁ k+ord₁ k)) (ha₂ : ∀ k,‖a₂ k‖≤B*S^(ord₂ k+ord₂ k))
      (hs₁ : ∀ k,s₁ k=1∨s₁ k= -1) (hs₂ : ∀ k,s₂ k=1∨s₂ k= -1),
      let b := actualFarBandChildDepth a j
      let R := (2:ℝ)^v
      let q := (2:ℝ)^(-(s:ℝ))
      let Err := T*S^(n+3)*q^(Jstat+1)
      ∀ (hpoly₁ : 0<D p.1→4*max 1 U≤R*D p.1→4*S^2/(R*D p.1)≤q→∀ t∈Icc (1/4:ℝ) 4,
          ‖shellOriginalInternalAngular Φ b₁ R t α p.1-
            ∑ k,farStationaryTerm n (ord₁ k) R (D p.1) (s₁ k) t (a₁ k)‖≤Err)
        (hpoly₂ : 0<D p.2→4*max 1 U≤R*D p.2→4*S^2/(R*D p.2)≤q→∀ t∈Icc (1/4:ℝ) 4,
          ‖shellOriginalInternalAngular Φ b₂ R t α p.2-
            ∑ k,farStationaryTerm n (ord₂ k) R (D p.2) (s₂ k) t (a₂ k)‖≤Err),
        (p∈actualFarComparable D→
          (c/(2:ℝ)^b≤D p.1 ∧ c/(2:ℝ)^b≤D p.2 ∧ S^2≤R*D p.1 ∧ S^2≤R*D p.2) ∧
          (∀ t∈Icc (1/4:ℝ) 4,‖shellOriginalInternalAngular Φ b₁ R t α p.1-
            ∑ k,farStationaryTerm n (ord₁ k) R (D p.1) (s₁ k) t (a₁ k)‖≤Err) ∧
          (∀ t∈Icc (1/4:ℝ) 4,‖shellOriginalInternalAngular Φ b₂ R t α p.2-
            ∑ k,farStationaryTerm n (ord₂ k) R (D p.2) (s₂ k) t (a₂ k)‖≤Err)) ∧
        (p∉actualFarComparable D→
          ‖shellOriginalInternalKernel Φ Φ b₁ b₂ R α α p‖≤
            C*B*(2:ℝ)^(-((s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal) := by
  obtain ⟨C,hC,H⟩ := actualFar_unbalanced_original_both (E:=E) n Jrad ord₁ ord₂
  refine ⟨C,hC,?_⟩
  intro N s l a j v hN hs haj hsep Φ hΦ D b₁ b₂ hb₁ hb₂ hmb₁ hmb₂ α _ p hp c S B U T hc hS hB hT hU hscale hD₁ hD₂
    hphase₁ hphase₂ a₁ a₂ s₁ s₂ ha₁ ha₂ hs₁ hs₂
  dsimp only
  intro hpoly₁ hpoly₂
  let b := actualFarBandChildDepth a j
  let R := (2:ℝ)^v
  let q := (2:ℝ)^(-(s:ℝ))
  let Err := T*S^(n+3)*q^(Jstat+1)
  have hc' : 0<c := (by positivity : 0<(2:ℝ)^(-(s:ℝ))).trans_le hc
  have hq : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hfreq (D' : ℝ) (hD : c/(2:ℝ)^b≤D') :
      0<D' ∧ 4*max 1 U≤R*D' ∧ 4*S^2/(R*D')≤q ∧ S^2≤R*D' := by
    have hD' := (div_pos hc' (by positivity)).trans_le hD
    obtain ⟨hf,hcon⟩ := actualFar_numeric_uniform_contraction N s l b v hN hs hsep S c D' (zero_le_one.trans hS) hscale hc hD
    have hS' : S^2≤R*D' := by
      have hcon' := hcon.trans hq
      have hh := (div_le_iff₀ (show 0<R*D' by dsimp [R]; positivity)).mp hcon'
      nlinarith
    exact ⟨hD',hU.trans hf,hcon,hS'⟩
  constructor
  · intro hcmp
    have hh := actualFarComparable_child_lower D (show 0<4*c by positivity) a j haj p hp hcmp hD₁ hD₂
    have hh₁ : c/(2:ℝ)^b≤D p.1 := by simpa [b] using hh.1
    have hh₂ : c/(2:ℝ)^b≤D p.2 := by simpa [b] using hh.2
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hfreq (D p.1) hh₁
    obtain ⟨g₁,g₂,g₃,g₄⟩ := hfreq (D p.2) hh₂
    exact ⟨⟨hh₁,hh₂,h₄,g₄⟩,hpoly₁ h₁ h₂ h₃,hpoly₂ g₁ g₂ g₃⟩
  · intro hcmp
    have hh := actualFarLargest_child_lower D (show 0<4*c by positivity) a j haj p hp hD₁ hD₂
    have hm : c/(2:ℝ)^b ≤ max (D p.1) (D p.2) := by simpa [b] using hh
    have hlarge₁ (h : 2*D p.2<D p.1) :
        c/(2:ℝ)^b≤D p.1 := by
      have hh : 0≤D p.2 := (by positivity : 0≤4*c*dist p.2.1 p.2.2).trans hD₂
      rwa [max_eq_left (by linarith : D p.2≤D p.1)] at hm
    have hlarge₂ (h : 2*D p.1<D p.2) :
        c/(2:ℝ)^b≤D p.2 := by
      have hh : 0≤D p.1 := (by positivity : 0≤4*c*dist p.1.1 p.1.2).trans hD₁
      rwa [max_eq_right (by linarith : D p.1≤D p.2)] at hm
    refine H Φ b₁ b₂ hΦ hb₁ hb₂ α D p hcmp R S B Err ((2:ℝ)^(-((s:ℝ)*Jrad))) (by dsimp [R]; positivity) hS hB (by dsimp [Err,q]; positivity)
      (by positivity) hphase₁ hphase₂ hmb₁ hmb₂ a₁ a₂ s₁ s₂ ha₁ ha₂ hs₁ hs₂ ?_ ?_
    · intro h
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hfreq (D p.1) (hlarge₁ h)
      have hf := (actualFar_numeric_uniform_contraction N s l b v hN hs hsep S c (D p.1) (zero_le_one.trans hS) hscale hc (hlarge₁ h)).1
      exact ⟨h₁,h₄,actualFar_unbalanced_decay n Jrad s hs hf,hpoly₁ h₁ h₂ h₃⟩
    · intro h
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hfreq (D p.2) (hlarge₂ h)
      have hf := (actualFar_numeric_uniform_contraction N s l b v hN hs hsep S c (D p.2) (zero_le_one.trans hS) hscale hc (hlarge₂ h)).1
      exact ⟨h₁,h₄,actualFar_unbalanced_decay n Jrad s hs hf,hpoly₂ h₁ h₂ h₃⟩

end
end Falconer
