import Falconer.RenGraphOriginalLocalZoom
import Falconer.RenGraphGoodProjectedAxes

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def renOriginalCoarseFibre (n : ℕ) (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (Q : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  P.filter fun p=>RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n) p=Q

/-- Good projection property on the subtype of the complete original
local cell image. Constants are unchanged by later subsetting. -/
def renOriginalLocalGoodAt
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (q β Cq Cβ H : ℝ)
    (Q : Fin d → ℤ) (P₀ : Finset (Fin d → ℤ)) (U : RenGraphNetTube d) : Prop :=
  let Δ := renDepthRadius n
  let Z := P₀.image (RenGraphNetTube.zoomPoint (2*n) n Q)
  let x := fun z : ↥Z=>renSampleCellCorner b 0 Δ (z:Fin d → ℤ)
  let u := U.physicalAxis b Δ
  ∀ a>0,∀ R₀ : Finset ↥Z,R₀.Nonempty  →  a*P₀.card  ≤  (R₀.card:ℝ)  →
    ∃ R' : Finset ↥Z,R'⊆R₀ ∧ (R₀.card:ℝ)  ≤  2*R'.card ∧
      (∀ c:E,∀ r ≥ Δ,((R'.filter fun p=>‖renPerpendicular u (x p)-c‖ ≤ r).card:ℝ) ≤
        (16*Cq/a^2)*R'.card*(2*r)^q) ∧
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r,Δ ≤ r  → r ≤ 1  →
        ((R'.filter fun p=>‖Wᗮ.orthogonalProjection (renPerpendicular u (x p)-c)‖ ≤ r).card:ℝ)^(k+2) ≤
          (4*Cβ*(2/a)^(k+2))*H^β*(R'.card:ℝ)^(k+2)*r^(β/2))

/-- Simultaneously choose good projection axes at every retained
coarse cell from the original complete local point set. No common
point subset is assumed between subsequent rich-parent and
projection selections. -/
theorem renGraph_good_original_locals
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k+1 ≤ d)
    (q t κ β B C Kp Kt1 KtM : ℝ)
    (hq : 0 ≤ q) (hqt : q ≤ t) (hβ : 0<β) (hβt : β ≤ t-(k:ℝ)) (hβκ : β ≤ κ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hKp : 1 ≤ Kp) (hKt1 : 1 ≤ Kt1) (hKtM : 1 ≤ KtM)
    (o : Fin d → ℝ) (P Pc : Finset (Fin d → ℤ)) (Tc : Finset (RenGraphNetTube d))
    (Fc : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (Dc : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius n) B C o Pc Tc Fc Dc)
    (hPc : Pc⊆P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n)))
    (hlocal : ∀ Q∈Pc,∀ c r,renDepthRadius (2*n) ≤ r  → r ≤ renDepthRadius n  →
      (renGraphPointCubeCount b o (renDepthRadius (2*n)) (renOriginalCoarseFibre n o P Q) c r:ℝ) ≤
        Kp*(renOriginalCoarseFibre n o P Q).card*(r/renDepthRadius n)^t)
    (hplate1 : renGraphPlateProfile b (renDepthRadius n) C Pc Fc Dc 1 Kt1 q)
    (hplateM : renGraphPlateProfile b (renDepthRadius n) C Pc Fc Dc (k+1) KtM κ) :
    let Δ := renDepthRadius n
    let R := max 1 (2*(d:ℝ))
    let A := renGraphAxisBandCost d B C
    let Kq := Kt1*A^q
    let Kβ := KtM*A^κ
    let Cq := (1+(n+1:ℕ)*2^q)^2*(Kp*4^t)*Kq
    let Cp := (2*R+1)^k*2^t*(Kp*4^t)
    let Cβ := (1+(n+1:ℕ)*2^β)^(k+2)*Cp^(k+1)*Kβ
    let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
    ∃ G : (Fin d → ℤ) → Finset (RenGraphNetTube d),
      (∀ Q∈Pc,G Q⊆Fc Q ∧ (Dc:ℝ) ≤ 2*(G Q).card) ∧
      ∀ Q∈Pc,∀ U∈G Q,
        renOriginalLocalGoodAt b n k q β Cq Cβ H Q (renOriginalCoarseFibre n o P Q) U := by
  dsimp only
  let Δ := renDepthRadius n
  let R := max 1 (2*(d:ℝ))
  let A := renGraphAxisBandCost d B C
  let Kq := Kt1*A^q
  let Kβ := KtM*A^κ
  let Cq : ℝ := (1+(n+1:ℕ)*(2:ℝ)^q)^2*(Kp*4^t)*Kq
  let Cp : ℝ := (2*R+1)^k*(2:ℝ)^t*(Kp*4^t)
  let Cβ : ℝ := (1+(n+1:ℕ)*(2:ℝ)^β)^(k+2)*Cp^(k+1)*Kβ
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let good := fun Q (GQ : Finset (RenGraphNetTube d)) =>
    Q∈Pc  →  GQ⊆Fc Q ∧ (Dc:ℝ) ≤ 2*GQ.card ∧
      ∀ U∈GQ,renOriginalLocalGoodAt b n k q β Cq Cβ H Q (renOriginalCoarseFibre n o P Q) U
  have hex (Q : Fin d → ℤ) : ∃ GQ : Finset (RenGraphNetTube d),good Q GQ := by
    by_cases hQ : Q∈Pc
    · let P₀ := renOriginalCoarseFibre n o P Q
      let Z := P₀.image (RenGraphNetTube.zoomPoint (2*n) n Q)
      have hP₀ : P₀.Nonempty := by
        obtain ⟨p,hp,hq⟩ := Finset.mem_image.mp (hPc hQ)
        exact ⟨p,Finset.mem_filter.mpr ⟨hp,hq⟩⟩
      have hpar (p : Fin d → ℤ) (hp : p∈P₀) := (Finset.mem_filter.mp hp).2
      obtain ⟨hZcard,hZbound,hZprofile⟩ := renGraph_original_local_zoom_profile b (2*n) n (by omega) o Q P₀ Kp t hpar (hlocal Q hQ)
      rw [show 2*n-n=n by omega] at hZbound hZprofile
      obtain ⟨GQ,hsub,hsize,hgood⟩ := renGraph_good_projection_axes b n k hk q t κ β B C d Kp Kt1 KtM
        hq hqt hβ hβt hβκ hB hC (Nat.cast_nonneg d) hKp hKt1 hKtM o 0 Pc Z Tc Fc Dc
        hgeom (hP₀.image _) hZbound hZprofile hplate1 hplateM Q hQ
      refine ⟨GQ,fun _=>⟨hsub,hsize,?_⟩⟩
      intro U hU
      unfold renOriginalLocalGoodAt
      dsimp only
      intro a ha R₀ hR₀ hRsize
      exact hgood U hU a ha R₀ hR₀ (by rw [hZcard]; exact hRsize)
    · exact ⟨∅,fun h=>(hQ h).elim⟩
  choose G hG using hex
  exact ⟨G,fun Q hQ=>⟨(hG Q hQ).1,(hG Q hQ).2.1⟩,fun Q hQ=>(hG Q hQ).2.2⟩

end
end Falconer
