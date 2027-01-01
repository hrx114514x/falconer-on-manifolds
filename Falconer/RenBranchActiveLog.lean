import Falconer.RenGraphActiveLogEnvelope
import Falconer.RenBranchGraphState

namespace Falconer
noncomputable section
open Classical Set Finset
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A fixed linear-depth upper bound for each actual initial graph log,
at arbitrary N (not only 2n). Inactive tubes are removed by the exact
original active-family restriction, retaining every original edge. -/
theorem renGraph_initial_active_log_envelope
    (d : ℕ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ Cj : ℝ,1 ≤ Cj ∧ ∀ N : ℕ,
      ∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ),
      renGraphNiceGeometry b (renDepthRadius N) B C o P T F D →
      let S := P.biUnion F
      S⊆T ∧ renGraphNiceGeometry b (renDepthRadius N) B C o P S F D ∧
      (⟨0,N,0,P,S,F,D,B,C,1,1⟩ : RenBranchGraphState d).logBound (Cj*(N+1:ℕ)) := by
  let K := max ((4*B+3)^d) ((d:ℝ)*(7*(4*C+3))^(d-1))
  obtain ⟨M,hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop K).exists
  let Cj : ℝ := 3*(d:ℝ)+3*(M:ℝ)+1
  have hCj : 1 ≤ Cj := by unfold Cj; linarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) d]
  refine ⟨Cj,hCj,?_⟩
  intro N b o P T F D hgeom
  dsimp only
  let δ := renDepthRadius N
  let S := P.biUnion F
  let H := M+N*d
  have hδ := renDepthRadius_pos N
  have hδ1 : δ ≤ 1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hP : P.card ≤ 2^H := by
    have hh := renGraph_bounded_point_card b δ B hδ hδ1 hB o P hgeom.1 hgeom.2.2.1
    have hK : (4*B+3)^d ≤ (2:ℝ)^M := (le_max_left _ _).trans hM
    have h := hh.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hδ.le _))
    rw [renDepthRadius_neg_nat_pow] at h
    rw [←pow_add] at h
    exact_mod_cast h
  obtain ⟨p,hp⟩ := hgeom.1
  have hF := hgeom.2.2.2.2 p hp
  have hD : D ≤ 2^H := by
    have hh := RenGraphNetTube.hit_card_sharp_near_real (F p) hδ hδ1 hC
      (fun u hu=>(hgeom.2.2.2.1 u (hF.1 hu)).1) (fun u hu=>(hgeom.2.2.2.1 u (hF.1 hu)).2) hF.2.2
    rw [hF.2.1] at hh
    have hK : (d:ℝ)*(7*(4*C+3))^(d-1) ≤ (2:ℝ)^M := (le_max_right _ _).trans hM
    have h := hh.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hδ.le _))
    rw [renDepthRadius_neg_nat_pow] at h
    rw [←pow_add] at h
    exact_mod_cast h.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by dsimp [H]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
  have hSc : S.card ≤ P.card*D := by
    calc
      _  ≤  ∑ p∈P,(F p).card := Finset.card_biUnion_le
      _ = ∑ _p∈P,D := Finset.sum_congr rfl fun p hp=>(hgeom.2.2.2.2 p hp).2.1
      _ = _ := by simp
  have hSsize : S.card ≤ 2^(2*H) := hSc.trans (by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul hP hD)
  have hProd : P.card*S.card ≤ 2^(3*H) := by
    rw [show 3*H=H+2*H by omega,pow_add]
    exact Nat.mul_le_mul hP hSsize
  have hLog {Z a:ℕ} (hZ:Z ≤ 2^a) : Nat.log 2 Z ≤ a := by
    simpa [Nat.log_pow (by omega : 1<2)] using Nat.log_mono_right (b:=2) hZ
  have hPlog := hLog hP
  have hSlog := hLog hSsize
  have hProdlog := hLog hProd
  have hbound : ((3*H+1:ℕ):ℝ) ≤ Cj*(N+1:ℕ) := by
    unfold H Cj
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) N]
  obtain ⟨hsub,hSgeom⟩ := renGraph_active_nice b δ B C o P T F D hgeom
  refine ⟨hsub,hSgeom,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le hCj (by exact_mod_cast (show 1≤N+1 by omega))
  · exact (show ((Nat.log 2 P.card+1:ℕ):ℝ) ≤ ((3*H+1:ℕ):ℝ) by exact_mod_cast (by omega)).trans hbound
  · exact (show ((Nat.log 2 S.card+1:ℕ):ℝ) ≤ ((3*H+1:ℕ):ℝ) by exact_mod_cast (by omega)).trans hbound
  · exact (show ((Nat.log 2 (P.card*S.card)+1:ℕ):ℝ) ≤ ((3*H+1:ℕ):ℝ) by exact_mod_cast (by omega)).trans hbound

end
end Falconer
