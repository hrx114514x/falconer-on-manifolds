import Falconer.RenWeakCVGridGroupReal
import Falconer.RenWeakCVGrouping
import Falconer.RenWeakCVGroupChartWidth
import Falconer.RenWeakCVGroupChartInjective

namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 200000

/-- Numeric constants for grouping and packing, independent of the actual
incidence data. -/
theorem renWeakCV_numeric (m d R : ℕ) {γ W : ℝ} (hγ : 0<γ) (hγ1 : γ≤1)
    (hW : 1≤W) (hR : 2≤R) :
    let A : ℝ := (d:ℝ)*d.factorial+(m:ℝ)*m.factorial+1
    let N : ℝ := 16*A*R+1
    let B : ℝ := 8*(d:ℝ)*A*W+1
    let τ := γ/(8*A*R)
    let D := γ/2
    let C : ℝ := (d:ℝ)*d.factorial/D
    2*C*τ*(R:ℝ)≤1 ∧
    (m.factorial:ℝ)*(m:ℝ)*(2*τ)≤γ/2 ∧
    2/τ+1≤N*γ⁻¹ ∧
    (4*(d:ℝ)*C*W+1)^d+1≤2*(B*γ⁻¹)^d := by
  dsimp only
  let A : ℝ := (d:ℝ)*d.factorial+(m:ℝ)*m.factorial+1
  let N : ℝ := 16*A*R+1
  let B : ℝ := 8*(d:ℝ)*A*W+1
  let τ := γ/(8*A*R)
  let D := γ/2
  let C : ℝ := (d:ℝ)*d.factorial/D
  change 2*C*τ*(R:ℝ)≤1 ∧ (m.factorial:ℝ)*(m:ℝ)*(2*τ)≤γ/2 ∧
    2/τ+1≤N*γ⁻¹ ∧ (4*(d:ℝ)*C*W+1)^d+1≤2*(B*γ⁻¹)^d
  have hA : 0<A := by dsimp [A]; positivity
  have hdA : (d:ℝ)*d.factorial≤A := by dsimp [A]; linarith [show 0≤(m:ℝ)*m.factorial by positivity]
  have hmA : (m:ℝ)*m.factorial≤A := by dsimp [A]; linarith [show 0≤(d:ℝ)*d.factorial by positivity]
  have hw0 : 0≤W := by linarith only [hW]
  have hR' : (1:ℝ)<R := by exact_mod_cast (by omega : 1<R)
  have hR0 : 0<(R:ℝ) := by linarith only [hR']
  have hB : 1≤B := by dsimp [B]; linarith [show 0≤8*(d:ℝ)*A*W by positivity]
  have hγinv : 1≤γ⁻¹ := (one_le_inv₀ hγ).mpr hγ1
  have hCbound : C≤2*A*γ⁻¹ := by
    dsimp [C,D]
    have he : (d:ℝ)*d.factorial/(γ/2)=2*((d:ℝ)*d.factorial)*γ⁻¹ := by field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdA (by norm_num)) (by positivity)
  have hC0 : 0≤C := by dsimp [C,D]; positivity
  refine ⟨?_,?_,?_,?_⟩
  · have he : 2*C*τ*(R:ℝ) = (d:ℝ)*d.factorial/(2*A) := by
      dsimp [C,τ,D]
      field_simp [hR0.ne',hγ.ne',hA.ne'] <;> ring
    rw [he]
    apply (div_le_iff₀ (by positivity : 0<2*A)).mpr
    linarith only [hdA,hA]
  · have hh : (m.factorial:ℝ)*(m:ℝ)≤A*R := by
      calc _ = (m:ℝ)*m.factorial := mul_comm _ _
           _ ≤ A := hmA
           _ = A*1 := by ring
           _ ≤ A*R := mul_le_mul_of_nonneg_left hR'.le hA.le
    have he : (m.factorial:ℝ)*(m:ℝ)*(2*τ)=γ*((m.factorial:ℝ)*(m:ℝ))/(4*A*R) := by
      dsimp [τ]
      field_simp [hR0.ne',hA.ne'] <;> ring
    rw [he]
    apply (div_le_iff₀ (by positivity : 0<4*A*R)).mpr
    have hh' := mul_le_mul_of_nonneg_left hh hγ.le
    have hh'' : 0≤γ*(A*R) := by positivity
    calc _ ≤ γ*(A*R) := hh'
         _ ≤ 2*(γ*(A*R)) := by linarith only [hh'']
         _ = _ := by ring
  · dsimp [N,τ]
    have he : 2/(γ/(8*A*R))=16*A*R*γ⁻¹ := by field_simp; ring
    rw [he,add_mul,one_mul]
    exact add_le_add_left hγinv _
  · have hbase : 4*(d:ℝ)*C*W+1≤B*γ⁻¹ := by
      dsimp [B]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCbound (show 0≤4*(d:ℝ) by positivity)) hw0
      calc
        _ ≤ 4*(d:ℝ)*(2*A*γ⁻¹)*W+γ⁻¹ := add_le_add hh hγinv
        _ = _ := by ring
    have hbase0 : 0≤4*(d:ℝ)*C*W+1 := add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hC0) hw0) zero_le_one
    have hbase1 : 1≤B*γ⁻¹ := by
      calc
        (1:ℝ) = 1*1 := by ring
        _ ≤ _ := mul_le_mul hB hγinv zero_le_one (by linarith only [hB])
    have hpow := pow_le_pow_left₀ hbase0 hbase d
    have hone := one_le_pow₀ hbase1 (n:=d)
    calc _ ≤ (B*γ⁻¹)^d+(B*γ⁻¹)^d := add_le_add hpow hone
         _ = _ := by ring

/-- Actual variable-direction nonendpoint multilinear Kakeya counting.
The wedge hypothesis is expressed as a squared Gram determinant floor;
the loss exponent is independent of the tube scale. -/
theorem renWeakCV_actual (n l : ℕ) {ε W : ℝ} (hε : 0<ε) (hW : 1≤W) :
    ∃ K : ℝ, 0<K ∧
    ∀ {ι : Type} (P : Finset (RenKakeyaSpace (n+2+l))) (T : Fin (n+2) → Finset ι)
      (a v : ι → RenKakeyaSpace (n+2+l))
      {γ δ : ℝ} (hγ : 0<γ) (hγ1 : γ≤1) (hδ : 0<δ) (hδ1 : δ≤1)
      (hv : ∀ t, ‖v t‖=1) (hP : ∀ p∈P, ‖p‖≤1)
      (hsep : ∀ p∈P, ∀ q∈P, p≠q → δ≤dist p q)
      (hhit : ∀ p∈P, ∃ f : Fin (n+2) → ι,
        (∀ i, f i∈T i ∧ ‖renPerpendicular (v (f i)) (p-a (f i))‖≤W*δ) ∧
        γ≤(renGram (fun i=>v (f i))).det),
      (P.card:ℝ) ≤ K*(γ⁻¹)^((n+2+l)*(n+3))*(δ⁻¹)^ε*
        ∏ i, ((T i).card:ℝ)^(1/((n:ℝ)+1)) := by
  obtain ⟨R,hR,hstep⟩ := renNear_choose_ratio n l hε
  let m := n+2
  let d := n+2+l
  let A : ℝ := (d:ℝ)*d.factorial+(m:ℝ)*m.factorial+1
  have hA : 0<A := by dsimp [A]; positivity
  have hdA : (d:ℝ)*d.factorial≤A := by dsimp [A]; linarith [show 0≤(m:ℝ)*m.factorial by positivity]
  have hmA : (m:ℝ)*m.factorial≤A := by dsimp [A]; linarith [show 0≤(d:ℝ)*d.factorial by positivity]
  have hR' : (1:ℝ)<R := by exact_mod_cast (by omega : 1<R)
  let N : ℝ := 16*A*R+1
  let B : ℝ := 8*(d:ℝ)*A*W+1
  have hB : 1≤B := by
    dsimp [B]
    have : 0≤W := by linarith
    linarith [show 0≤8*(d:ℝ)*A*W by positivity]
  have hN : 1≤N := by dsimp [N]; linarith [show 0≤16*A*(R:ℝ) by positivity]
  let K := 2*N^(d*m)*B^d*(R:ℝ)^ε
  refine ⟨K,?_,?_⟩
  · dsimp [K]
    have hB' : 0<B := by linarith
    have hN' : 0<N := by linarith
    positivity
  intro ι P T a v γ δ hγ hγ1 hδ hδ1 hv hP hsep hhit
  let τ := γ/(8*A*R)
  let D := γ/2
  let C : ℝ := (d:ℝ)*d.factorial/D
  have hD : 0<D := by dsimp [D]; positivity
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hC : 0<C := by dsimp [C,d]; positivity
  obtain ⟨hsmall,hsmall',hSbase,hpack_const⟩ := renWeakCV_numeric m d R hγ hγ1 hW hR
  change 2*C*τ*(R:ℝ)≤1 at hsmall
  change (m.factorial:ℝ)*(m:ℝ)*(2*τ)≤γ/2 at hsmall'
  change 2/τ+1≤N*γ⁻¹ at hSbase
  change (4*(d:ℝ)*C*W+1)^d+1≤2*(B*γ⁻¹)^d at hpack_const
  obtain ⟨h,hh,hh'⟩ := renWeakCV_grid_height hR' hδ hδ1
  have hRh : 1≤δ*(R:ℝ)^h := by
    have h := mul_le_mul_of_nonneg_left hh hδ.le
    rw [mul_inv_cancel₀ hδ.ne'] at h
    exact h
  obtain ⟨S,label,groups,hScard,hlabel,hcover,hgram,hgroups,hcount⟩ :=
    renWeakCV_group_witness (volume : Measure (RenKakeyaSpace (n+2+l)))
      P T a v hv hτ hsmall' hhit
  have hS : (S.card:ℝ) ≤ (N*γ⁻¹)^d := by
    apply hScard.trans
    have hdim : Module.finrank ℝ (RenKakeyaSpace (n+2+l))=d := by simp [RenKakeyaSpace,d]
    rw [hdim]
    exact pow_le_pow_left₀ (by positivity : 0≤2/τ+1) hSbase d
  let F : ℝ := ∏ i, ((T i).card:ℝ)^(1/((n:ℝ)+1))
  have hF : 0≤F := Finset.prod_nonneg fun i _=>Real.rpow_nonneg (Nat.cast_nonneg (T i).card) _
  let L : ℝ := 2*(B*γ⁻¹)^d*((R:ℝ)*δ⁻¹)^ε*F
  have hL : 0≤L := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (mul_nonneg (by linarith only [hB]) (inv_nonneg.mpr hγ.le)) d))
    (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg R) (inv_nonneg.mpr hδ.le)) _)) hF
  have hgroup : ∀ q ∈ Fintype.piFinset (fun _ : Fin (n+2) => S), (groups q).Nonempty →
      ((groups q).card:ℝ)≤L := by
    intro q hq hne
    have hp (p : RenKakeyaSpace (n+2+l)) (hp : p∈groups q) : p∈P := (hgroups q p hp).1
    have hGram : D^2≤(renGram (fun i=>(q i:RenKakeyaSpace (n+2+l)))).det := by
      apply (show D^2≤γ/2 by dsimp [D]; nlinarith [mul_le_mul_of_nonneg_left hγ1 hγ.le]).trans
      exact hgram q hne
    have hunit (i : Fin (n+2)) : ‖(q i:RenKakeyaSpace (n+2+l))‖=1 := by
      simpa [mem_sphere,dist_zero_right] using (q i).property
    have hhg : ∀ p∈groups q, ∀ i, ∃ t∈T i, ‖v t-(q i:RenKakeyaSpace (n+2+l))‖≤τ ∧
          ‖renPerpendicular (v t) (p-a t)‖≤W*δ := by
      intro p hp i
      obtain ⟨t,ht,hl,hh⟩ := (hgroups q p hp).2 i
      refine ⟨t,ht,?_,hh⟩
      rw [← hl]
      exact (hlabel t).2
    obtain ⟨G,U,hG,hU,hbound,hs,hits,hpack⟩ :=
      renWeakCV_group_chart_width (groups q) T a v (fun i=>(q i:RenKakeyaSpace (n+2+l)))
        hD hτ.le hδ zero_le_one hR'.le hW hunit hGram hsmall
        (fun p hp' => hP p (hp p hp'))
        (fun p hp' q hq' hne => hsep p (hp p hp') q (hp q hq') hne) hhg
    have H := renWeakCV_chart_grid_real (R:=R) (h:=h) (groups q) T U a v G
      hW hC hδ hε hR hRh hh' hstep hG hU
      (fun p hp=>by simpa [C,d] using hbound p hp) hs (by simpa [C,d,mul_assoc] using hits) hpack
    apply H.trans
    dsimp [L,F]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpack_const
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg R) (inv_nonneg.mpr hδ.le)) ε)) hF
  have H := hcount L hgroup hL
  apply H.trans
  calc
    _ ≤ ((N*γ⁻¹)^d)^m*L := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg S.card) hS m) hL
    _ = _ := by
      dsimp [L,K,F]
      rw [← pow_mul, mul_pow, mul_pow, Real.mul_rpow (Nat.cast_nonneg R) (inv_nonneg.mpr hδ.le)]
      have he : d*m+d=(n+2+l)*(n+3) := by dsimp [d,m]; ring
      rw [← he]
      calc
        _ = 2*N^(d*m)*B^d*(R:ℝ)^ε*((γ⁻¹)^(d*m)*(γ⁻¹)^d)*(δ⁻¹)^ε*
          (∏ i, ((T i).card:ℝ)^(1/((n:ℝ)+1))) := by ring
        _ = _ := by rw [← pow_add]

end
end Falconer
