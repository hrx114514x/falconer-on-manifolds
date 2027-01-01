import Falconer.RenRegularCostAbsorbFixedWidth
import Falconer.RenRegularCostAbsorb
import Falconer.RenGraphActiveLogEnvelope
import Falconer.RenRegularProductStrongSmallPower

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual half-scale regular Ren dual incidence improvement from the
independent strong slicing theorem. The original graph is used at
depth 2n, the scalar law and selected product at depth n. All four
original cardinality logs are absorbed uniformly; all original profile
losses and the failed global degree ratio use a single exponent.
No other product or dual-incidence assertion is a premise. -/
theorem renGraph_regular_dual_relative_fixed_width_from_strong
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+1≤d)
    (q t κ β η : ℝ)
    (hq : 0≤q) (hqt : q<t) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hη : 0<η) (hηq : 2*η≤q)
    (hStrong : ∀ B C : ℝ,0≤B → 0≤C → ∃ Ns : ℕ,∀ n≥Ns,
      let δ := renDepthRadius n
      let Bmax := renRegularFixedBound d B C
      renGraphStrongAffineSliceAt b δ k (t-q) (renRegularFixedKappa k β) Bmax (4*Bmax+C+2) δ
        (δ^(-η)) (δ^(-3*η)) (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η))) :
    ∃ ε : ℝ, ε>0 ∧ ∀ B C : ℝ,0≤B → 0≤C → ∃ N : ℕ,∀ n≥N,
      ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
      (Kp Kr Kt KtM : ℝ),
      let δ := renDepthRadius n
      1≤Kp → 1≤Kr → 1≤Kt → 1≤KtM →
      Kp≤δ^(-ε) → Kr≤δ^(-ε) → Kt≤δ^(-ε) → KtM≤δ^(-ε) →
      renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D →
      renGraphPointProfile b (renDepthRadius (2*n)) o P Kp t →
      ((P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) δ)).card:ℝ)≤Kr*δ^(-t) →
      renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q →
      renGraphPlateProfile b (renDepthRadius (2*n)) C P F D (k+1) KtM κ →
      (D:ℝ)*δ^(-2*q-ε)<(T.card:ℝ) := by
  obtain ⟨ε,hε,HAbsorb⟩ := renRegularCost_five_absorb_fixed_width d k q t κ β η hη
  refine ⟨ε,hε,?_⟩
  intro B C hB hC
  obtain ⟨Na,hAbsorb⟩ := HAbsorb B C hB hC
  obtain ⟨Nl,hLogs⟩ := renGraph_nice_active_logs_subpower d B C ε hB hC hε
  obtain ⟨Ng,hFixed⟩ := renRegular_fixed_geometry_absorb d k B C β η hB hC hβ.le hη
  obtain ⟨Ns,hStrongN⟩ := hStrong B C hB hC
  let N := max (max Na Nl) (max Ng Ns)
  refine ⟨N,?_⟩
  intro n hn o P T F D Kp Kr Kt KtM
  dsimp only
  let δ := renDepthRadius n
  let T' := P.biUnion F
  let U := δ^(-ε)
  have hδ := renDepthRadius_pos n
  have hNa : Na≤n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hNl : Nl≤n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hNg : Ng≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hNs : Ns≤n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hU : 1≤U := by
    rw [show U=δ^(-ε) by rfl,Real.rpow_neg hδ.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hδ _)).mpr (renDepthRadius_rpow_le_one n ε hε.le)
  intro hKp hKr hKt hKtM hKp' hKr' hKt' hKtM' hgeom hpoint hregular hplate hplateM
  by_contra! hfail
  obtain ⟨hTsub,hgeom'⟩ := renGraph_active_nice b (renDepthRadius (2*n)) B C o P T F D hgeom
  have hfail' : (T'.card:ℝ)≤U*D*δ^(-2*q) := by
    calc
      _ ≤ (T.card:ℝ) := by exact_mod_cast Finset.card_le_card hTsub
      _ ≤ (D:ℝ)*δ^(-2*q-ε) := hfail
      _ = _ := by rw [show -2*q-ε= -ε+(-2*q) by ring,Real.rpow_add hδ]; unfold U; ring
  obtain ⟨hsmall,hL,hLs,hA,hsmallf,hsmallc,hsmallz⟩ := hFixed n hNg
  obtain ⟨P',hP'n,hP'sub,hP'size,hReady⟩ :=
    renGraph_regular_actual_product b n k hk B C q t κ β Kp Kr Kt KtM U hB hC hq hqt ht
      hβ hβt hβκ hKp hKr hKt hKtM (by linarith) o P T' F D hgeom' hpoint hregular hplate hplateM hfail'
      hsmallf hsmallc hsmallz
  let Jp : ℝ := (Nat.log 2 P.card+1:ℕ)
  let J₀ : ℝ := (Nat.log 2 T'.card+1:ℕ)
  let J₁ : ℝ := (Nat.log 2 (P'.card*T'.card)+1:ℕ)
  let Jf : ℝ := (Nat.log 2 P'.card+1:ℕ)
  obtain ⟨hJp,hJ₀,hJ₁,hJf⟩ := hLogs n hNl b o P T F D hgeom P' hP'sub
  let x : Fin 9→ℝ := ![Kp,Kr,Kt,KtM,U,Jp,J₀,J₁,Jf]
  have hX : ∀ i,1≤x i ∧ x i≤δ^(-ε) := by
    intro i
    fin_cases i
    · exact ⟨hKp,hKp'⟩
    · exact ⟨hKr,hKr'⟩
    · exact ⟨hKt,hKt'⟩
    · exact ⟨hKtM,hKtM'⟩
    · exact ⟨hU,le_rfl⟩
    · exact ⟨by dsimp [x,Jp]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 T'.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (P'.card*T'.card)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P'.card)],hJp⟩
    · exact ⟨by dsimp [x,J₀]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 T'.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (P'.card*T'.card)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P'.card)],hJ₀⟩
    · exact ⟨by dsimp [x,J₁]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 T'.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (P'.card*T'.card)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P'.card)],hJ₁⟩
    · exact ⟨by dsimp [x,Jf]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 T'.card),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (P'.card*T'.card)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 P'.card)],hJf⟩
  let cost := renRegularCostsFromLosses d n k B C q t κ β x
  have hReady' : renRegularProductReady b n k o q t cost := by
    simpa [cost,renRegularCostsFromLosses,x,Jp,J₀,J₁,Jf] using hReady
  obtain ⟨hKy,hKx,hax,haD,hbT⟩ := hAbsorb n hNa x hX
  obtain ⟨hB0,hBmax,hCeq,hκeq⟩ := renRegularCosts_fixed_geometry d n k B C q t κ β hB hC x
  have hC0 : 0≤cost.C := by rw [hCeq]; positivity
  have hκ0 : 0≤cost.κ := by rw [hκeq]; unfold renRegularFixedKappa; positivity
  have hK1 : 1≤cost.Kx := renRegularCosts_transverse_ge_one d n k B C q t κ β hβ.le x (hX 8).1
  have hA' : (renProductPlateConstant d (2*cost.B) cost.C)^cost.κ≤δ^(-η) := by
    rw [hCeq,hκeq]
    refine (Real.rpow_le_rpow ?_ ?_ (by unfold renRegularFixedKappa; positivity)).trans hA
    · unfold renProductPlateConstant; positivity
    · unfold renProductPlateConstant
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hStrong' : renGraphStrongAffineSliceAt b δ k (t-q) cost.κ cost.B (4*cost.B+cost.C) δ
      (δ^(-η)) (δ^(-3*η)) (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η)) := by
    rw [hCeq,hκeq]
    intro U₀ o₀ Y S hY hYb hYp hM hG hPl
    exact hStrongN n hNs U₀ o₀ Y S hY (fun y hy=>(hYb y hy).trans hBmax) hYp hM
      (fun a ha=>⟨(hG a ha).1,(hG a ha).2.1,(hG a ha).2.2.1,
        fun i=>((hG a ha).2.2.2 i).trans (by linarith)⟩) hPl
  exact ren_regular_product_ready_small_power_strong b n k (by omega) o q t η hη hηq cost
    hB0 hC0 hK1 hκ0 hReady' hsmall hKy hKx hax haD hbT
    (by rw [hCeq]; exact hL) (by rw [hCeq]; exact hLs) hA' hStrong'

end
end Falconer
