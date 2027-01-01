import Falconer.RenGraphRegularPointPreparation
import Falconer.RenGraphTwoScaleActualRich

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Full regular two-scale preparation from the original fine
actual graph. Every profile, original coarse parent capacity and
local parent mass is obtained from original data. No assumed
half-scale point law remains. -/
theorem renGraph_regular_two_scale_configuration
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ)
    (B C q t κ Kp Kr Kt KtM : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (hKp : 1 ≤ Kp) (hKr : 1 ≤ Kr) (hKt : 1 ≤ Kt) (hKtM : 1 ≤ KtM)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius (2*n)) o P Kp t)
    (hregular : ((P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n))).card:ℝ) ≤ Kr*(renDepthRadius n)^(-t))
    (hplate : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q)
    (hplateM : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D (k+1) KtM κ) :
    let δ := renDepthRadius (2*n)
    let Δ := renDepthRadius n
    let π := RenGraphNetTube.coarsePoint o δ Δ
    let τ := RenGraphNetTube.coarseTag (d:=d) δ Δ
    let Jp : ℝ := (Nat.log 2 P.card+1:ℕ)
    let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
    let A₀ : ℝ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
    let A₁ : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
    ∃ (P' Pc : Finset (Fin d → ℤ)) (Tc : Finset (RenGraphNetTube d))
      (Fc : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (Dc : ℕ)
      (Pz : (Fin d → ℤ) → Finset (Fin d → ℤ))
      (Tz : (Fin d → ℤ) → Finset (RenGraphNetTube d))
      (Fz : (Fin d → ℤ) → (Fin d → ℤ) → Finset (RenGraphNetTube d))
      (Dz : (Fin d → ℤ) → ℕ),
      let J₁ : ℝ := (Nat.log 2 (P'.card*T.card)+1:ℕ)
      P'⊆P ∧ (P.card:ℝ) ≤ Jp*P'.card ∧
      renGraphNiceGeometry b δ B C o P' T F D ∧
      renGraphPointProfile b δ o P' (Jp*Kp) t ∧
      renGraphPlateProfile b δ C P' F D 1 Kt q ∧
      renGraphPlateProfile b δ C P' F D (k+1) KtM κ ∧
      renGraphNiceGeometry b Δ (B+d*Δ) (C+B+5) o Pc Tc Fc Dc ∧ Pc⊆P'.image π ∧
      renGraphPointProfile b Δ o Pc (2*Jp*J₀^2*Kp*3^t) t ∧
      renGraphPlateProfile b Δ (C+B+5) Pc Fc Dc 1 (8*J₀*J₁*Kt*A₀^q) q ∧
      renGraphPlateProfile b Δ (C+B+5) Pc Fc Dc (k+1) (8*J₀*J₁*KtM*A₀^κ) κ ∧
      (∀ Q∈Pc,∀ c r,δ ≤ r  → r ≤ Δ  →
        (renGraphPointCubeCount b o δ (P'.filter fun p=>π p=Q) c r:ℝ) ≤
          (2*Jp*Kp*Kr)*(P'.filter fun p=>π p=Q).card*(r/Δ)^t) ∧
      (∀ Q∈Pc,renGraphNiceGeometry b Δ d (C+2) 0 (Pz Q) (Tz Q) (Fz Q) (Dz Q) ∧
        renGraphPointProfile b Δ 0 (Pz Q) (32*Jp*J₀^5*J₁*Kp*Kr) t ∧
        renGraphPlateProfile b Δ (C+2) (Pz Q) (Fz Q) (Dz Q) 1 (64*J₀^3*J₁*Kt*A₁^q) q ∧
        ((Tc.card:ℝ)*(Tz Q).card*D ≤ 512*J₀^3*J₁*T.card*Dc*(Dz Q))) ∧
      (∀ u∈Tc, (renParentFibre T τ u).card*Tc.card ≤ 2*T.card) ∧
      (∀ Q∈Pc,∀ u∈Fc Q,
        (D:ℝ)*(P'.filter fun p=>π p=Q).card ≤ 16*J₀^2*J₁*Dc*
          (renParentFibre (renParentEdges (P'.filter fun p=>π p=Q) T F) (fun z=>τ z.2) u).card) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let π := RenGraphNetTube.coarsePoint o δ Δ
  let τ := RenGraphNetTube.coarseTag (d:=d) δ Δ
  let Jp : ℝ := (Nat.log 2 P.card+1:ℕ)
  let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
  let A₀ : ℝ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let A₁ : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  obtain ⟨P',hP',hPsub,hPsize,hpf,hpc,hcell,hlocal⟩ :=
    renGraph_regular_point_preparation b n o P hgeom.1 t Kp Kr ht hKp hKr hpoint hregular
  let J₁ : ℝ := (Nat.log 2 (P'.card*T.card)+1:ℕ)
  have hJp : 1 ≤ Jp := by dsimp only [Jp]; push_cast; linarith [show 0 ≤ (Nat.log 2 P.card:ℝ) by positivity]
  have hgeom' : renGraphNiceGeometry b δ B C o P' T F D := ⟨hP',hgeom.2.1,
    fun p hp=>hgeom.2.2.1 p (hPsub hp),hgeom.2.2.2.1,fun p hp=>hgeom.2.2.2.2 p (hPsub hp)⟩
  have hplate' : renGraphPlateProfile b δ C P' F D 1 Kt q := fun p hp=>hplate p (hPsub hp)
  have hplateM' : renGraphPlateProfile b δ C P' F D (k+1) KtM κ := fun p hp=>hplateM p (hPsub hp)
  obtain ⟨Pc,Tc,Fc,Dc,Pz,Tz,Fz,Dz,hcg,hPc,hTc,hPcsize,hFc,hzg,hpointc,hpointz,hplates,hcap,hmass⟩ :=
    renGraph_two_scale_actual_zoom_rich b (2*n) n (by omega) B C hB hC o P' T F D hgeom'
  have htc := hplates 1 q Kt hq hKt hplate'
  have htcM := (hplates (k+1) κ KtM hκ hKtM hplateM').1
  have hKpc : 0 ≤ 2*Jp*Kp*3^t := by positivity
  have hKlocal : 1 ≤ 2*Jp*Kp*Kr := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hJp) hKp) hKr
  have hcp := hpointc t (2*Jp*Kp*3^t) hKpc hpc
  have hcp' : renGraphPointProfile b Δ o Pc (2*Jp*J₀^2*Kp*3^t) t := by
    intro c r hr hr1
    exact (hcp c r hr hr1).trans_eq (by ring)
  refine ⟨P',Pc,Tc,Fc,Dc,Pz,Tz,Fz,Dz,hPsub,hPsize,hgeom',hpf,hplate',hplateM',hcg,hPc,hcp',htc.1,htcM,?_,?_,hcap,hmass⟩
  · exact fun Q hQ=>hlocal Q (hPc hQ)
  · intro Q hQ
    have h := hzg Q hQ
    have hzprof := hpointz Q hQ t (2*Jp*Kp*Kr) ht hKlocal (hlocal Q (hPc hQ))
    have hzprof' : renGraphPointProfile b Δ 0 (Pz Q) (32*Jp*J₀^5*J₁*Kp*Kr) t := by
      rw [show Δ=renDepthRadius (2*n-n) by rw [show 2*n-n=n by omega]]
      intro c r hr hr1
      exact (hzprof c r hr hr1).trans_eq (by ring)
    have he : renDepthRadius (2*n-n)=Δ := by rw [show 2*n-n=n by omega]
    have hnice := h.1
    rw [he] at hnice
    have htube := htc.2 Q hQ
    rw [he] at htube
    exact ⟨hnice,hzprof',htube,h.2.2.2.2.1⟩

end
end Falconer
