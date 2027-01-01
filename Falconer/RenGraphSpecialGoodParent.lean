import Falconer.RenCoarseLowEnergyRefine
import Falconer.RenCoarseSpecialNeighbourhood
import Falconer.RenGraphLongitudinalProfile

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Complete special original coarse tube and longitudinal slots
selection from actual good-projection labels of original coarse
configuration. Every slot carries an original selected Q and same
good original parent U, with genuine positive exponent t−q. -/
theorem renGraph_special_good_parent
    (b : OrthonormalBasis (Fin d) ℝ E) (n : ℕ)
    (B C Kp Kt q t : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hKp : 1 ≤ Kp) (hKt : 1 ≤ Kt) (hq : 0 ≤ q) (hqt : q ≤ t)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F G : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius n) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius n) o P Kp t)
    (hplate : renGraphPlateProfile b (renDepthRadius n) C P F D 1 Kt q)
    (hG : ∀ p∈P,G p⊆F p ∧ (D:ℝ) ≤ 2*(G p).card) :
    let Δ := renDepthRadius n
    let M := (Kt*(renGraphPairPlateCost d B C)^q*D*Δ^q)*((1+(n+1:ℕ)*2^t)*(Kp*4^t))
    let Λ := 128*M^2*(P.card:ℝ)^2/(D:ℝ)^2
    let L : ℝ := ((2*⌈2*C⌉₊+1)^(d-1):ℕ)
    ∃ U∈T,∃ Q₀ Q₁ : Finset (Fin d → ℤ),∃ Y : Finset ℤ,∃ Q : ℤ → Fin d → ℤ,
      Q₀.Nonempty ∧ Q₁⊆Q₀ ∧ Q₀⊆P ∧
      (D:ℝ)*P.card ≤ 8*T.card*Q₀.card ∧ (Q₀.card:ℝ) ≤ 2*Q₁.card ∧
      (Q₁.card:ℝ) ≤ L*Y.card ∧ Y=Q₁.image (fun p=>p U.chart) ∧
      (∀ y∈Y,Q y∈Q₁ ∧ Q y U.chart=y ∧ U∈G (Q y)) ∧
      (∀ c r,Δ ≤ r  →
        ((Y.filter fun y:ℤ=>|o U.chart+Δ*(y:ℝ)-c| ≤ r).card:ℝ) ≤
          ((4*Λ/(Q₀.card:ℝ)^2)*L*(4*C+4)^(t-q))*Y.card*r^(t-q)) := by
  dsimp only
  let Δ := renDepthRadius n
  let M := (Kt*(renGraphPairPlateCost d B C)^q*D*Δ^q)*((1+(n+1:ℕ)*2^t)*(Kp*4^t))
  let Λ := 128*M^2*(P.card:ℝ)^2/(D:ℝ)^2
  let L : ℝ := ((2*⌈2*C⌉₊+1)^(d-1):ℕ)
  have hΔ := renDepthRadius_pos n
  have hP0 : 0<(P.card:ℝ) := by exact_mod_cast hgeom.1.card_pos
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hgeom.2.1
  have hM : 0<M := by dsimp [M,renGraphPairPlateCost]; positivity
  have hΛ : 0<Λ := by dsimp [Λ]; positivity
  obtain ⟨P',G',hsub,hsize,hgood⟩ := ren_coarse_low_energy_refine b n B C Kp Kt q t hB hC hKp hKt hq hqt o P T F G D
    hgeom hpoint hplate hG
  have hGG (p : Fin d → ℤ) (hp : p∈P') :
      G' p⊆G p ∧ G' p⊆T ∧ (D:ℝ) ≤ 4*(G' p).card ∧
        ∀ u∈G' p,renCoarseTubePointEnergy Δ (t-q) o P G u ≤ Λ := by
    obtain ⟨h1,h2,h3⟩ := hgood p hp
    exact ⟨h1,h1.trans ((hG p (hsub hp)).1.trans (hgeom.2.2.2.2 p (hsub hp)).1),h2,h3⟩
  obtain ⟨U,hU,Q₀,hQ₀,hQsub,hQsize,hQedge,hQE⟩ :=
    ren_coarse_special_neighbourhood P P' T G G' D hgeom.2.1 hgeom.1 hsub hsize Δ (t-q) Λ hΔ o hGG
  obtain ⟨Q₁,hQ₁sub,hQ₁size,hQ₁profile⟩ :=
    ren_coarse_neighbourhood_trim Δ (t-q) Λ hΔ (sub_nonneg.mpr hqt) hΛ o Q₀ hQ₀ hQE
  have hQ₀sub : Q₀⊆P := hQsub.trans hsub
  have hQs (p : Fin d → ℤ) (hp : p∈Q₁) :
      U∈G p ∧ U.hit Δ (C*Δ) (RenGraphNetTube.gridPoint o Δ p) := by
    have hp₀ := hQ₁sub hp
    have hp' := hQsub hp₀
    have hpP := hQ₀sub hp₀
    have hUg := (hgood p hp').1 (hQedge p hp₀)
    exact ⟨hUg,(hgeom.2.2.2.2 p hpP).2.2 U ((hG p hpP).1 hUg)⟩
  let Y : Finset ℤ := Q₁.image (fun p=>p U.chart)
  obtain ⟨hYsize,hYprofile⟩ := renGraph_longitudinal_profile Δ C (t-q) (4*Λ/(Q₀.card:ℝ)^2)
    hΔ hC (sub_nonneg.mpr hqt) (by positivity) o U Q₁ (hgeom.2.2.2.1 U hU).2
    (fun p hp=>(hQs p hp).2) hQ₁profile
  have hrep (y : ℤ) : ∃ Q : Fin d → ℤ,y∈Y  → Q∈Q₁ ∧ Q U.chart=y ∧ U∈G Q := by
    by_cases hy : y∈Y
    · obtain ⟨Q,hQ,he⟩ := Finset.mem_image.mp hy
      exact ⟨Q,fun _=>⟨hQ,he,(hQs Q hQ).1⟩⟩
    · exact ⟨0,fun h=>(hy h).elim⟩
  choose Q hQ using hrep
  exact ⟨U,hU,Q₀,Q₁,Y,Q,hQ₀,hQ₁sub,hQ₀sub,hQsize,hQ₁size,hYsize,rfl,hQ,hYprofile⟩

end
end Falconer
