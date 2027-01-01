import Falconer.RenGraphNiceTransfers
import Falconer.RenGraphSharpPairReal
import Falconer.RenUniformSubpower

namespace Falconer
noncomputable section
open Classical Set Finset Filter
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Restrict to the exact active tube family. All original edges
and point-wise degrees remain literally unchanged. -/
theorem renGraph_active_nice
    (b : OrthonormalBasis (Fin d) ℝ E) (δ B C : ℝ) (o : Fin d→ℝ)
    (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (h : renGraphNiceGeometry b δ B C o P T F D) :
    let T' := P.biUnion F
    T'⊆T ∧ renGraphNiceGeometry b δ B C o P T' F D := by
  dsimp only
  have hsub : P.biUnion F⊆T := by
    intro u hu
    obtain ⟨p,hp,huF⟩ := Finset.mem_biUnion.mp hu
    exact (h.2.2.2.2 p hp).1 huF
  refine ⟨hsub,h.1,h.2.1,h.2.2.1,fun u hu=>h.2.2.2.1 u (hsub hu),?_⟩
  intro p hp
  exact ⟨fun u hu=>Finset.mem_biUnion.mpr ⟨p,hp,hu⟩,(h.2.2.2.2 p hp).2⟩

/-- All bounded physical grid cells lie in an integer coordinate
box about an actual occupied cell, with explicit dimension constant. -/
theorem renGraph_bounded_point_card
    (b : OrthonormalBasis (Fin d) ℝ E) (δ B : ℝ)
    (hδ : 0<δ) (hδ1 : δ≤1) (hB : 0≤B)
    (o : Fin d→ℝ) (P : Finset (Fin d→ℤ))
    (hP : P.Nonempty) (hbound : ∀ p∈P,‖renSampleCellCorner b o δ p‖≤B) :
    (P.card:ℝ)≤(4*B+3)^d*δ^(-(d:ℝ)) := by
  obtain ⟨p₀,hp₀⟩ := hP
  have hc : P.card≤(2*⌈2*B/δ⌉₊+1)^d := by
    apply RenGraphNetTube.index_box_card P p₀ ⌈2*B/δ⌉₊
    intro p hp i
    let x := renSampleCellCorner b o δ p
    let y := renSampleCellCorner b o δ p₀
    have hx : b.repr x i=o i+δ*(p i:ℝ) := renGraphLift_coord b _ _
    have hy : b.repr y i=o i+δ*(p₀ i:ℝ) := renGraphLift_coord b _ _
    have hnorm (w : E) : |b.repr w i|≤‖w‖ :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr w) i :
        |b.repr w i|≤‖b.repr w‖).trans_eq (b.repr.norm_map w)
    have hxy := (abs_sub (b.repr x i) (b.repr y i)).trans (add_le_add
      ((hnorm x).trans (hbound p hp)) ((hnorm y).trans (hbound p₀ hp₀)))
    rw [hx,hy,show o i+δ*(p i:ℝ)-(o i+δ*(p₀ i:ℝ))=δ*((p i:ℝ)-(p₀ i:ℝ)) by ring,
      abs_mul,abs_of_pos hδ] at hxy
    exact ((le_div_iff₀ hδ).mpr (by linarith)).trans (Nat.le_ceil _)
  have hbox : 2*(⌈2*B/δ⌉₊:ℝ)+1≤(4*B+3)/δ := by
    apply (le_div_iff₀ hδ).mpr
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0≤2*B/δ)) hδ
    rw [show (2*B/δ+1)*δ=2*B+δ by field_simp] at hh
    nlinarith
  calc
    _ ≤ (2*(⌈2*B/δ⌉₊:ℝ)+1)^d := by exact_mod_cast hc
    _ ≤ ((4*B+3)/δ)^d := pow_le_pow_left₀ (by positivity) hbox _
    _ = _ := by rw [Real.rpow_neg hδ.le,Real.rpow_natCast,div_pow,div_eq_mul_inv]

theorem renDepthRadius_neg_nat_pow (N m : ℕ) :
    renDepthRadius N^(-(m:ℝ))=(2:ℝ)^(N*m) := by
  rw [Real.rpow_neg (renDepthRadius_pos N).le,Real.rpow_natCast]
  unfold renDepthRadius
  rw [←pow_mul,inv_pow,inv_inv]

/-- Exact logarithmic envelope for all four original cardinality log
factors. The active tube family is a subset of the original family,
not a multiplicity-weighted surrogate. -/
theorem renGraph_nice_active_log_envelope
    (d : ℕ) (B C : ℝ) (hB : 0≤B) (hC : 0≤C) :
    ∃ M : ℕ,∀ n : ℕ,∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ),
      renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D →
      ∀ P'⊆P, let T' := P.biUnion F
        Nat.log 2 P.card+1≤6*d*n+3*M+1 ∧
        Nat.log 2 T'.card+1≤6*d*n+3*M+1 ∧
        Nat.log 2 (P'.card*T'.card)+1≤6*d*n+3*M+1 ∧
        Nat.log 2 P'.card+1≤6*d*n+3*M+1 := by
  let K := max ((4*B+3)^d) ((d:ℝ)*(7*(4*C+3))^(d-1))
  obtain ⟨M,hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop K).exists
  refine ⟨M,?_⟩
  intro n b o P T F D hgeom P' hPsub
  dsimp only
  let δ := renDepthRadius (2*n)
  let T' := P.biUnion F
  let A := M+2*n*d
  have hδ := renDepthRadius_pos (2*n)
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hP : P.card≤2^A := by
    have hh := renGraph_bounded_point_card b δ B hδ hδ1 hB o P hgeom.1 hgeom.2.2.1
    have hK : (4*B+3)^d≤(2:ℝ)^M := (le_max_left _ _).trans hM
    have h := hh.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hδ.le _))
    rw [renDepthRadius_neg_nat_pow] at h
    rw [←pow_add] at h
    exact_mod_cast h
  obtain ⟨p,hp⟩ := hgeom.1
  have hF := hgeom.2.2.2.2 p hp
  have hD : D≤2^A := by
    have hh := RenGraphNetTube.hit_card_sharp_near_real (F p) hδ hδ1 hC
      (fun u hu=>(hgeom.2.2.2.1 u (hF.1 hu)).1) (fun u hu=>(hgeom.2.2.2.1 u (hF.1 hu)).2) hF.2.2
    rw [hF.2.1] at hh
    have hK : (d:ℝ)*(7*(4*C+3))^(d-1)≤(2:ℝ)^M := (le_max_right _ _).trans hM
    have h := hh.trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hδ.le _))
    rw [renDepthRadius_neg_nat_pow] at h
    rw [←pow_add] at h
    exact_mod_cast h.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by dsimp [A]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
  have hTc : T'.card≤P.card*D := by
    calc
      _ ≤ ∑ p∈P,(F p).card := Finset.card_biUnion_le
      _ = ∑ _p∈P,D := Finset.sum_congr rfl fun p hp=>(hgeom.2.2.2.2 p hp).2.1
      _ = _ := by simp
  have hT' : T'.card≤2^(2*A) := hTc.trans (by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul hP hD)
  have hP' : P'.card≤2^A := (Finset.card_le_card hPsub).trans hP
  have hProd : P'.card*T'.card≤2^(3*A) := by
    rw [show 3*A=A+2*A by omega,pow_add]
    exact Nat.mul_le_mul hP' hT'
  have hLog {X a : ℕ} (hX : X≤2^a) : Nat.log 2 X≤a := by
    simpa [Nat.log_pow (by omega : 1<2)] using Nat.log_mono_right (b:=2) hX
  have hPlog := hLog hP
  have hTlog := hLog hT'
  have hProdlog := hLog hProd
  have hP'log := hLog hP'
  dsimp [A] at *
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

/-- All four logarithms above are eventually absorbed by an arbitrarily
small dyadic power, uniformly over original bounded graph inputs. -/
theorem renGraph_nice_active_logs_subpower
    (d : ℕ) (B C ε : ℝ) (hB : 0≤B) (hC : 0≤C) (hε : 0<ε) :
    ∃ N : ℕ,∀ n≥N,∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ),
      renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D →
      ∀ P'⊆P, let T' := P.biUnion F
        ((Nat.log 2 P.card+1:ℕ):ℝ)≤renDepthRadius n^(-ε) ∧
        ((Nat.log 2 T'.card+1:ℕ):ℝ)≤renDepthRadius n^(-ε) ∧
        ((Nat.log 2 (P'.card*T'.card)+1:ℕ):ℝ)≤renDepthRadius n^(-ε) ∧
        ((Nat.log 2 P'.card+1:ℕ):ℝ)≤renDepthRadius n^(-ε) := by
  obtain ⟨M,hM⟩ := renGraph_nice_active_log_envelope d B C hB hC
  obtain ⟨u,hu,N,hN⟩ := ren_subpower_depth_add (ι:=Unit) (6*d) (3*M+1) (by omega) ε hε
  refine ⟨N,?_⟩
  intro n hn b o P T F D hgeom P' hP'
  have hh := (hN n hn (fun _=>1) (fun _=>⟨le_rfl,by
    rw [Real.rpow_neg (renDepthRadius_pos n).le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos (renDepthRadius_pos n) u) |>.mpr (renDepthRadius_rpow_le_one n u hu.le)⟩)).2
  push_cast at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hM n b o P T F D hgeom P' hP'
  have hBound : ((6*d*n+3*M+1:ℕ):ℝ)≤renDepthRadius n^(-ε) := by push_cast; linarith
  exact ⟨(by exact_mod_cast h₁ : ((Nat.log 2 P.card+1:ℕ):ℝ)≤_).trans hBound,
    (by exact_mod_cast h₂ : ((Nat.log 2 (P.biUnion F).card+1:ℕ):ℝ)≤_).trans hBound,
    (by exact_mod_cast h₃ : ((Nat.log 2 (P'.card*(P.biUnion F).card)+1:ℕ):ℝ)≤_).trans hBound,
    (by exact_mod_cast h₄ : ((Nat.log 2 P'.card+1:ℕ):ℝ)≤_).trans hBound⟩

end
end Falconer
