import Falconer.RenGoodProjectedAxes
import Falconer.RenGraphAxisBandProfile
import Falconer.RenGraphEuclideanBallProfile

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ} {X : Type*} [DecidableEq X]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem ren_subtype_filter_card (P : Finset X) (f : X → Prop) [DecidablePred f] :
    ((Finset.univ : Finset ↥P).filter fun p : ↥P=>f (p:X)).card=(P.filter f).card := by
  have he : (Finset.univ : Finset ↥P)=P.attach := by ext p; simp
  rw [he,Finset.filter_attach,Finset.card_map,Finset.card_attach]

/-- Actual coarse graph axis law and original normalized local point
cells satisfy the finite projection proposition. The selected axes
are original coarse tube labels through the same original coarse
point, with no deduplication or substitute direction set. -/
theorem renGraph_good_projection_axes
    (b : OrthonormalBasis (Fin d) ℝ E) (N k : ℕ) (hk : k+1 ≤ d)
    (q t κ β B C Bz Kp Kt1 KtM : ℝ)
    (hq : 0 ≤ q) (hqt : q ≤ t) (hβ : 0<β) (hβt : β ≤ t-(k:ℝ)) (hβκ : β ≤ κ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBz : 0 ≤ Bz) (hKp : 1 ≤ Kp)
    (hKt1 : 1 ≤ Kt1) (hKtM : 1 ≤ KtM)
    (o oz : Fin d → ℝ) (P Pz : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D)
    (hPz : Pz.Nonempty)
    (hbound : ∀ p∈Pz,‖renSampleCellCorner b oz (renDepthRadius N) p‖ ≤ Bz)
    (hpoint : renGraphPointProfile b (renDepthRadius N) oz Pz Kp t)
    (hplate1 : renGraphPlateProfile b (renDepthRadius N) C P F D 1 Kt1 q)
    (hplateM : renGraphPlateProfile b (renDepthRadius N) C P F D (k+1) KtM κ)
    (p : Fin d → ℤ) (hp : p∈P) :
    let δ := renDepthRadius N
    let R := max 1 (2*Bz)
    let A := renGraphAxisBandCost d B C
    let Kq := Kt1*A^q
    let Kβ := KtM*A^κ
    let Cq := (1+(N+1:ℕ)*2^q)^2*(Kp*4^t)*Kq
    let Cp := (2*R+1)^k*2^t*(Kp*4^t)
    let Cβ := (1+(N+1:ℕ)*2^β)^(k+2)*Cp^(k+1)*Kβ
    let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
    let x := fun z : ↥Pz=>renSampleCellCorner b oz δ (z:Fin d → ℤ)
    let u := fun v : RenGraphNetTube d=>v.physicalAxis b δ
    ∃ S : Finset (RenGraphNetTube d),S⊆F p ∧ (D:ℝ) ≤ 2*S.card ∧
      ∀ v∈S,∀ a>0,∀ P' : Finset ↥Pz,P'.Nonempty  → a*Pz.card ≤ (P'.card:ℝ)  →
        ∃ P'' : Finset ↥Pz,P''⊆P' ∧ (P'.card:ℝ) ≤ 2*P''.card ∧
          (∀ c : E,∀ r ≥ δ,((P''.filter fun z=>‖renPerpendicular (u v) (x z)-c‖ ≤ r).card:ℝ) ≤
             (16*Cq/a^2)*P''.card*(2*r)^q) ∧
          (∀ c : E,∀ W : Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r,δ ≤ r  → r ≤ 1  →
            ((P''.filter fun z=>‖Wᗮ.orthogonalProjection (renPerpendicular (u v) (x z)-c)‖ ≤ r).card:ℝ)^(k+2) ≤
              (4*Cβ*(2/a)^(k+2))*H^β*(P''.card:ℝ)^(k+2)*r^(β/2)) := by
  dsimp only
  let δ := renDepthRadius N
  let R := max 1 (2*Bz)
  let A := renGraphAxisBandCost d B C
  let Kq := Kt1*A^q
  let Kβ := KtM*A^κ
  let x := fun z : ↥Pz=>renSampleCellCorner b oz δ (z:Fin d → ℤ)
  let u := fun v : RenGraphNetTube d=>v.physicalAxis b δ
  have hδ := renDepthRadius_pos N
  have ht : 0 ≤ t := hq.trans hqt
  have hκ : 0 ≤ κ := hβ.le.trans hβκ
  have hA : 1 ≤ A := by dsimp [A,renGraphAxisBandCost]; nlinarith
  have hKq : 1 ≤ Kq := one_le_mul_of_one_le_of_one_le hKt1 (Real.one_le_rpow hA hq)
  have hKβ : 1 ≤ Kβ := one_le_mul_of_one_le_of_one_le hKtM (Real.one_le_rpow hA hκ)
  have hKp' : 1 ≤ Kp*4^t := one_le_mul_of_one_le_of_one_le hKp (Real.one_le_rpow (by norm_num) ht)
  have hR : 1 ≤ R := le_max_left _ _
  have hFc := (hgeom.2.2.2.2 p hp).2.1
  have hG : (F p).Nonempty := Finset.card_pos.mp (hFc ▸ hgeom.2.1)
  have hX : Nonempty ↥Pz := by obtain ⟨z,hz⟩ := hPz; exact ⟨⟨z,hz⟩⟩
  have hx (z : ↥Pz) : ‖x z‖ ≤ R/2 := (hbound z z.property).trans (by dsimp [R]; linarith [le_max_right (1:ℝ) (2*Bz)])
  have hball (c : E) (r : ℝ) (hr : δ ≤ r) :
      ((Finset.univ.filter fun z : ↥Pz=>‖x z-c‖ ≤ r).card:ℝ) ≤ (Kp*4^t)*(Fintype.card ↥Pz)*r^t := by
    change (((Finset.univ : Finset ↥Pz).filter fun z : ↥Pz=> (fun w : Fin d → ℤ=>‖renSampleCellCorner b oz δ w-c‖ ≤ r) (z:Fin d→ℤ)).card:ℝ) ≤ _
    rw [ren_subtype_filter_card Pz (fun w : Fin d→ℤ=>‖renSampleCellCorner b oz δ w-c‖≤r),Fintype.card_coe]
    exact renGraph_euclidean_ball_profile b hδ oz Pz Kp t hKp ht hpoint c r hr
  have hline (W : Submodule ℝ E) (hW : Module.finrank ℝ W=1) (r : ℝ) (hr : δ ≤ r) :
      (((F p).filter fun v=>‖Wᗮ.orthogonalProjection (u v)‖ ≤ r).card:ℝ) ≤ Kq*(F p).card*r^q := by
    rw [hFc]
    exact renGraph_axis_band_profile b hδ hB hC o P T F D 1 Kt1 q hKt1 hq hgeom hplate1 p hp W hW r hr
  have hband (W : Submodule ℝ E) (hW : Module.finrank ℝ W=k+1) (r : ℝ) (hr : δ ≤ r) :
      (((F p).filter fun v=>‖Wᗮ.orthogonalProjection (u v)‖ ≤ r).card:ℝ) ≤ Kβ*(F p).card*r^β := by
    by_cases hr1 : r ≤ 1
    · have hh := renGraph_axis_band_profile b hδ hB hC o P T F D (k+1) KtM κ hKtM hκ hgeom hplateM p hp W hW r hr
      rw [hFc]
      exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hr) hr1 hβκ) (by positivity))
    · exact (show (((F p).filter fun v=>‖Wᗮ.orthogonalProjection (u v)‖ ≤ r).card:ℝ) ≤ (F p).card by exact_mod_cast Finset.card_filter_le _ _).trans
        (by
          have hh : 1 ≤ Kβ*r^β := one_le_mul_of_one_le_of_one_le hKβ (Real.one_le_rpow (le_of_not_ge hr1) hβ.le)
          have hh' := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (F p).card : 0≤((F p).card:ℝ))
          nlinarith)
  have hh := ren_good_projected_axes x (F p) u hX hG N k hk q t β (Kp*4^t) Kq Kβ R
    hq hqt hβ hβt hKp' hKq hKβ hR hx hball (fun v _=>v.physicalAxis_unit b δ) hline hband
  obtain ⟨S,hS,hsize,hgood⟩ := hh
  rw [hFc] at hsize
  refine ⟨S,hS,hsize,?_⟩
  intro v hv a ha P' hP' hlarge
  exact hgood v hv a ha P' hP' (by simpa using hlarge)

end
end Falconer
