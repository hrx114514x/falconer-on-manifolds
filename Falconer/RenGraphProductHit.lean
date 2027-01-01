import Falconer.RenGraphAnisotropicZoom
import Falconer.RenActualPointCells

namespace Falconer
noncomputable section
open Classical
namespace RenGraphNetTube
variable {d : ℕ}

/-- Exact common coordinate origin for all anisotropically rescaled
product cells: original longitudinal grid, zero transverse grid. -/
def productOrigin (U : RenGraphNetTube d) (o : Fin d→ℝ) : Fin d→ℝ :=
  fun i=>if i=U.chart then o i else 0

def productPoint (U : RenGraphNetTube d) (y : ℤ) (z : Fin d→ℤ) : Fin d→ℤ :=
  fun i=>if i=U.chart then y else z i

theorem productPoint_injective (U : RenGraphNetTube d) (y : ℤ) :
    Set.InjOn (U.productPoint y) {z | z U.chart=0} := by
  intro z hz w hw he
  funext i
  by_cases hi : i=U.chart
  · subst i
    exact hz.trans hw.symm
  · have hh := congrFun he i
    simpa [productPoint,hi] using hh

/-- Exact anisotropic graph incidences persist after snapping the
longitudinal coordinate to its original coarse level and the
transverse coordinates to the rounded projected cell. No change of
tube label and no extra tube multiplicity are needed. -/
theorem productPoint_hit
    (n : ℕ) (U T : RenGraphNetTube d)
    (hparent : T.coarseTag (renDepthRadius (2*n)) (renDepthRadius n)=U)
    (C : ℝ) (hC : 0≤C)
    (o : Fin d→ℝ) (Q p z : Fin d→ℤ)
    (hcell : coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n) p=Q)
    (hhit : T.hit (renDepthRadius (2*n)) (C*renDepthRadius (2*n))
      (gridPoint o (renDepthRadius (2*n)) p))
    (htrans : ∀ i≠U.chart,
      |gridPoint 0 (renDepthRadius n) z i-
        U.anisotropicPoint (renDepthRadius n) (gridPoint o (renDepthRadius (2*n)) p) i|≤renDepthRadius n) :
    (anisotropicTag (2*n) n U T).hit (renDepthRadius n) ((C+2)*renDepthRadius n)
      (gridPoint (U.productOrigin o) (renDepthRadius n) (U.productPoint (Q U.chart) z)) := by
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let V := anisotropicTag (2*n) n U T
  let x := gridPoint o δ p
  let y := U.anisotropicPoint Δ x
  let z' := gridPoint (U.productOrigin o) Δ (U.productPoint (Q U.chart) z)
  have hΔ := renDepthRadius_pos n
  have hn : n≤2*n := by omega
  have hn' : 2*n-n=n := by omega
  have hc : T.chart=U.chart := by simpa [coarseTag] using congrArg RenGraphNetTube.chart hparent
  have hVchart : V.chart=U.chart := hc
  have hs : ∀ i,|V.sl Δ i|≤1 := by
    have hh := (anisotropicTag_parent_bounds (2*n) n hn U T hparent).1
    rw [hn'] at hh
    exact hh
  have hhit' : V.hit Δ (C*Δ) y := by
    have hh := anisotropicTag_hit (2*n) n hn U T hc C hC x hhit
    rw [hn'] at hh
    exact hh
  have hnear (i : Fin d) : |z' i-y i|≤Δ := by
    by_cases hi : i=U.chart
    · subst i
      have hh := coarsePoint_near (δ:=δ) hΔ o p U.chart
      rw [hcell] at hh
      simpa [z',y,x,δ,Δ,anisotropicPoint,productOrigin,productPoint,gridPoint] using hh
    · simpa [z',productOrigin,productPoint,gridPoint,hi] using htrans i hi
  intro i
  have he : z' i-(V.sl Δ i*z' V.chart+V.it Δ i)=
      (y i-(V.sl Δ i*y V.chart+V.it Δ i))+(z' i-y i)-V.sl Δ i*(z' V.chart-y V.chart) := by ring
  change |z' i-(V.sl Δ i*z' V.chart+V.it Δ i)|≤(C+2)*Δ
  rw [he]
  have h1 := abs_add_le (y i-(V.sl Δ i*y V.chart+V.it Δ i)) (z' i-y i)
  have h2 := abs_sub ((y i-(V.sl Δ i*y V.chart+V.it Δ i))+(z' i-y i)) (V.sl Δ i*(z' V.chart-y V.chart))
  have h3 : |V.sl Δ i*(z' V.chart-y V.chart)|≤Δ := by
    rw [abs_mul]
    exact (mul_le_mul (hs i) (hnear V.chart) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  linarith [hhit' i,hnear i]

end RenGraphNetTube
end
end Falconer
