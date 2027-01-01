import Falconer.ActualRetainedParallel

/-! A single compact segment set supplies the physical two-cap
estimate uniformly for all finite grids at every scale. In particular,
the constants are chosen before the occupied family and do not deteriorate
as the discretization becomes finer. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

def retainedCompactSegments (S : Set E) (D : ℝ) : Set (FixedFrameSegment E) :=
  (S ×ˢ (Icc (0:ℝ) D ×ˢ sphere (0:E) 1)) ∩
    (fun p => p.1+p.2.1 • p.2.2) ⁻¹' S

theorem retainedCompactSegments_compact {S : Set E} (hS : IsCompact S) (D : ℝ) :
    IsCompact (retainedCompactSegments S D) := by
  apply (hS.prod (isCompact_Icc.prod (isCompact_sphere _ _))).inter_right
  exact hS.isClosed.preimage (continuous_fst.add ((continuous_fst.comp continuous_snd).smul
    (continuous_snd.comp continuous_snd)))

/-- Every ordered pair of distinct points in the compact ball has a
segment representative in this fixed compact set. -/
theorem retainedCompactSegments_of_ne {r : ℝ} {x y : E}
    (hx : x ∈ closedBall (0:E) r) (hy : y ∈ closedBall (0:E) r) (hne : y ≠ x) :
    ∃ p ∈ retainedCompactSegments (closedBall (0:E) r) (2*r),
      p.1 = x ∧ p.1+p.2.1 • p.2.2 = y := by
  let ℓ := ‖y-x‖
  have hℓ : 0 < ℓ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let v := ℓ⁻¹ • (y-x)
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hℓ)]
    exact inv_mul_cancel₀ hℓ.ne'
  have he : ℓ • v = y-x := by
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hℓ.ne',one_smul]
  have hℓ' : ℓ ≤ 2*r := by
    have hx' : ‖x‖ ≤ r := by simpa [mem_closedBall,dist_zero_right] using hx
    have hy' : ‖y‖ ≤ r := by simpa [mem_closedBall,dist_zero_right] using hy
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨(x,ℓ,v),⟨⟨hx,⟨⟨hℓ.le,hℓ'⟩,by simpa [mem_sphere,dist_zero_right] using hv⟩⟩,?_⟩,rfl,?_⟩
  · change x+ℓ • v ∈ closedBall 0 r
    rw [he,show x+(y-x)=y by abel]
    exact hy
  · change x+ℓ • v = y
    rw [he]
    abel

/-- Cap implication for arbitrary distinct points of a smaller compact
ball, with a single constant and zoom threshold chosen uniformly
before any grid or direction test is considered. -/
theorem actual_retained_uniform_twoCap_points
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ B,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ B,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    (r : ℝ) (hr : closedBall (0:E) r ⊆ B) :
    ∃ c > (0:ℝ), ∃ ε > (0:ℝ), ε ≤ δ ∧ ∀ e, 0 < e → e < ε →
      ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r, y ≠ x →
      ∃ q : E, ‖q‖ = 1 ∧ ∀ τ w, ‖w‖ = 1 →
        ‖e • retainedAngular Ψ (e,(w,y)) - e • retainedAngular Ψ (e,(w,x))‖ ≤ τ →
        dist w q ≤ c*τ/dist (e • y) (e • x) ∨
        dist w (-q) ≤ c*τ/dist (e • y) (e • x) := by
  let K := retainedCompactSegments (closedBall (0:E) r) (2*r)
  have hK : IsCompact K := retainedCompactSegments_compact (isCompact_closedBall _ _) _
  have hends (p : FixedFrameSegment E) (hp : p ∈ K) :
      p.1 ∈ B ∧ p.1+p.2.1 • p.2.2 ∈ B := ⟨hr hp.1.1,hr hp.2⟩
  have hunit (p : FixedFrameSegment E) (hp : p ∈ K) : ‖p.2.2‖ = 1 :=
    by simpa [mem_sphere,dist_zero_right] using hp.1.2.2
  obtain ⟨c,hc,ε,hε,hεδ,H⟩ := uniform_physical_retained_twoCap n hδ hO hB hcB
    hΨ hflat hSphere hinv hodd hK hends hunit
  refine ⟨c,hc,ε,hε,hεδ,?_⟩
  intro e he heε x hx y hy hne
  obtain ⟨p,hp,hpx,hpy⟩ := retainedCompactSegments_of_ne hx hy hne
  obtain ⟨q,hq,_,_,_,Hq⟩ := H e (by simpa [abs_of_pos he] using heε) p hp
  refine ⟨q,hq,?_⟩
  intro τ w hw ht
  have hd : 0 < dist (e • y) (e • x) := by
    apply dist_pos.mpr
    intro h
    have h' := congrArg (fun v : E => e⁻¹ • v) h
    simp only [smul_smul,inv_mul_cancel₀ he.ne',one_smul] at h'
    exact hne h'
  dsimp only at Hq
  rw [hpy,hpx] at Hq
  exact Hq τ w hw hd ht

/-- Actual normalized-class parallel test with the genuine physical
phase and profile. Both the geometry and the coarse occupancy assumptions
are reduced to the original phase chart and original normalized masses. -/
theorem actual_retained_uniform_parallel_for_grid
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ B,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ B,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    (r : ℝ) (hr : closedBall (0:E) r ⊆ B) :
    ∃ c > (0:ℝ), ∃ ε > (0:ℝ), ε ≤ δ ∧ ∀ e, 0 < e → e < ε →
      ∀ (μ ν : Measure E) (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
      (s : Finset (Fin d → ℤ)) (a : Fin d → ℤ), a ∈ s →
      ∀ (m : ℕ → ℝ) (g p N : ℕ), g ≤ p → p ≤ N →
      let center := retainedGridCenter b o ((2:ℝ)^(-(p:ℝ)))
      let point := fun z => e⁻¹ • center (if z ∈ s then z else a)
      let ang := fun w z => e • retainedAngular Ψ (e,(w,point z))
      (∀ z, point z ∈ closedBall (0:E) r) →
      ∀ (R err S C A k w τ : ℝ),
      2 ≤ R → 0 ≤ S → 1 ≤ C → 1 ≤ A → c*w ≤ A → 0 ≤ w →
      τ ≤ w*(2:ℝ)^(-(p:ℝ)) → ν univ ≤ 1 →
      (∀ x : E, ∀ r', (2:ℝ)^(-(N:ℝ)) ≤ r' → r' ≤ 1 →
        ν (closedBall x r') ≤ ENNReal.ofReal (C*r'^S)) →
      (∀ z ∈ s, ENNReal.ofReal ((2:ℝ)^(-m p-err)) ≤
        μ (retainedPhysicalCell b o ((2:ℝ)^(-(p:ℝ))) z)) →
      (∀ j ∈ Finset.Icc g p, ∀ z ∈ s,
        μ (retainedPhysicalCell b o ((2:ℝ)^(-(j:ℝ)))
          (retainedPhysicalParent (p-j) z)) ≤ ENNReal.ofReal ((2:ℝ)^(-m j+err))) →
      (∀ j ∈ Finset.Icc g p, m p-S*(p:ℝ)-(m j-S*(j:ℝ)) ≤ k) →
      ∀ T : ℝ≥0∞,
      let near := s.filter (fun z => dist (center z) (center a) ≤ R*(2:ℝ)^(-(g:ℝ)))
      T * ν {v | T ≤ parallelTestCount near (fun z => parallelDirectionEvent ang a z τ) v} ≤
        1 + ((Finset.Icc g p).card : ℝ≥0∞) *
          ENNReal.ofReal ((((2*(R+2)+1)^d*(2:ℝ)^(2*err))*(2*C*A^S))*(2:ℝ)^k) := by
  obtain ⟨c,hc,ε,hε,hεδ,H⟩ := actual_retained_uniform_twoCap_points n hδ hO hB hcB
    hΨ hflat hSphere hinv hodd r hr
  refine ⟨c,hc,ε,hε,hεδ,?_⟩
  intro e he heε μ ν b o s a ha m g p N hgp hp
  dsimp only
  let center := retainedGridCenter b o ((2:ℝ)^(-(p:ℝ)))
  let point := fun z => e⁻¹ • center (if z ∈ s then z else a)
  let ang := fun w z => e • retainedAngular Ψ (e,(w,point z))
  intro hPoint R err S C A k w τ hR hS hC hA hcw hw hτ hsub hF hFine hCoarse hprof T
  have heI : e ∈ Ioo (-δ) δ := ⟨by linarith,heε.trans_le hεδ⟩
  have hAng (z : Fin d → ℤ) : ContinuousOn (fun w => ang w z) {w : E | ‖w‖ = 1} :=
    retainedAngular_continuousOn_sphere (isOpen_Ioo.prod (hO.prod hB)) hΨ e (point z)
      (fun w hw => ⟨heI,hSphere w hw,hr (hPoint z)⟩)
  have hCenter : ∀ z ∈ s, e • point z = center z := by
    intro z hz
    dsimp [point]
    rw [if_pos hz,smul_smul,mul_inv_cancel₀ he.ne',one_smul]
  have hne (z : Fin d → ℤ) (hz : z ∈ s.erase a) : point z ≠ point a := by
    intro h
    have H' := congrArg (fun x : E => e • x) h
    change e • point z = e • point a at H'
    rw [hCenter z (Finset.mem_of_mem_erase hz),hCenter a ha] at H'
    exact (Finset.mem_erase.mp hz).1 (retainedGridCenter_injective b o
      (by positivity : 0 < (2:ℝ)^(-(p:ℝ))) H')
  have hExist (z : Fin d → ℤ) (hz : z ∈ s.erase a) := H e he heε (point a)
    (hPoint a) (point z) (hPoint z) (hne z hz)
  let q : (Fin d → ℤ) → E := fun z => if hz : z ∈ s.erase a then
    Classical.choose (hExist z hz) else 0
  have hq (z : Fin d → ℤ) (hz : z ∈ s.erase a) :
      ∀ w', ‖w'‖ = 1 → ‖ang w' z-ang w' a‖ ≤ τ →
        dist w' (q z) ≤ c*τ/dist (center z) (center a) ∨
        dist w' (-q z) ≤ c*τ/dist (center z) (center a) := by
    simp only [q,dif_pos hz]
    have hh := (Classical.choose_spec (hExist z hz)).2 τ
    intro w' hw' ht
    have h := hh w' hw' ht
    simpa only [hCenter z (Finset.mem_of_mem_erase hz),hCenter a ha] using h
  exact actual_retained_parallel_class_bad_mass μ ν b o s a ha m hgp hp hR hS hC hA
    hcw hc.le hw hτ hsub hF hFine hCoarse hprof ang hAng q hq T

end
end Falconer
