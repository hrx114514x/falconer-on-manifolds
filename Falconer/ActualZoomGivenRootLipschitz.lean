import Falconer.ActualStationaryRootLipschitz
import Falconer.UniformZoomMorse
import Falconer.ActualZoomInverseIntegral
import Falconer.ZoomTwoCriticalGraphs

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump (FixedFrameMorseParameter E)]

/-- The given positive critical selector of the SAME phase Ψ agrees
with the local smooth positive roots. Thus its actual Lipschitz bound
on a compact normalized parameter family follows from a finite chart
cover, without choosing a different phase or selector. -/
theorem actualZoom_given_positiveRoot_lipschitz
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖=1 → w∈O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁=radialNormalize q₂ → Ψ (a,(q₁,x))=Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q∈O → ∀ x∈R, Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p∈K, p.1∈R ∧ p.1+p.2.1 • p.2.2∈R)
    (hunit : ∀ p∈K, ‖p.2.2‖=1)
    (w₀ : FixedFrameMorseParameter E → E)
    (hw : ∀ p∈Icc (-(δ/2)) (δ/2)×ˢK, ‖w₀ p‖=1 ∧
      zoomAngularGradient Ψ p.1 ((w₀ p,p.2.1),p.2.2)=0 ∧
      0<zoomInversePhase Ψ p (w₀ p)) :
    ∃ ε>0, ε≤δ ∧ ∃ L>0, ∀ p∈Icc (-(ε/2)) (ε/2)×ˢK,
      ∀ p'∈Icc (-(ε/2)) (ε/2)×ˢK, dist (w₀ p) (w₀ p')≤L*dist p p' := by
  classical
  obtain ⟨ε,hε,hεδ,N,χ,hχ,hχb,hχsum,H⟩ := uniform_zoomSegment_morse_partition n
    hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have hcC : IsCompact C := isCompact_Icc.prod hK
  choose x e T U b m ρ hx he ho hU hxU hρ hχc hχs hb hval hpos hcrit
    hbase hsec hD hm hforward hLD hLc hphase using fun i : Fin N => H i i.isLt
  let χ' : Fin N → FixedFrameMorseParameter E → ℝ := fun i => χ i
  have hχsum' (p : FixedFrameMorseParameter E) (hp : p∈C) : ∑ i : Fin N, χ' i p = 1 :=
    (Fin.sum_univ_eq_sum_range (fun i => χ i p) N).trans (hχsum p hp)
  have hCsub : C⊆Icc (-(δ/2)) (δ/2)×ˢK :=
    Set.prod_mono (Icc_subset_Icc (by linarith) (by linarith)) (fun _ h => h)
  have hpU (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p∈tsupport (χ' i)) : p∈U i :=
    (hphase i (p,0) ⟨ball_subset_ball (by linarith [hρ i]) (hχs i hp),
      mem_ball_self (mul_pos (by norm_num : (0:ℝ)<3) (hρ i))⟩).2.1
  let f := fun (i : Fin N) p => gnomonicChart (e i) (T i) (b i p)
  have heq (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p∈C) (hs : p∈tsupport (χ' i)) :
      f i p = w₀ p := by
    have hW := hw p (hCsub hp)
    have hh := (hcrit i p (hpU i p hs) hp (w₀ p) hW.1).1 hW.2.1
    rcases hh with H | H
    · exact H.symm
    · exfalso
      have hfw : ‖f i p‖=1 := norm_gnomonicChart (e i) (T i) (he i) (ho i) _
      have hpi : p.1 ∈ Ioo (-δ) δ := ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
      have hseg : ∀ t∈Icc (0:ℝ) 1, p.2.1+(t*p.2.2.1) • p.2.2.2∈R := by
        intro t ht
        have H := hcR (hends p.2 hp.2).1 (hends p.2 hp.2).2
          (show 0≤1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
        convert H using 1 <;> simp [smul_add,smul_smul,sub_smul] <;> abel
      have hneg := zoomSegmentPhase_neg_pole hO hR hΨ
        (hodd p.1 hpi (f i p) (hSphere _ hfw) (hSphere _ (by simpa using hfw)))
        hpi (hSphere _ hfw) (hSphere _ (by simpa using hfw)) hseg
      have hpp := hpos i p (hpU i p hs)
      change 0<zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (f i p) at hpp
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (-f i p) =
        -zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (f i p) at hneg
      have hv := hW.2.2
      change 0<zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w₀ p) at hv
      rw [H,hneg] at hv
      linarith
  have hcover (p : FixedFrameMorseParameter E) (hp : p∈C) : ∃ i, χ' i p≠0 := by
    by_cases H : ∃ i : Fin N, χ' i p≠0
    · exact H
    · exfalso
      have hh (i : Fin N) : χ' i p=0 := Classical.not_not.mp (fun hn => H ⟨i,hn⟩)
      have Hs := hχsum' p hp
      simp [hh] at Hs
  have hnorm (p : FixedFrameMorseParameter E) (hp : p∈C) : ‖w₀ p‖≤1 := (hw p (hCsub hp)).1.le
  obtain ⟨L,hL,HL⟩ := finite_stationary_root_compact_lipschitz C hcC χ'
    (fun i => (hχ i).continuous) U hU (fun i p hp => hpU i p hp.2) f
    (fun i => ((gnomonicChart_contDiff (e i) (T i)).comp_contDiffOn (hb i)).of_le (by simp))
    w₀ hcover heq 1 zero_le_one hnorm
  exact ⟨ε,hε,hεδ,L,hL,HL⟩
end
end Falconer
