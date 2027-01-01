import Falconer.SameLawMaskFamily
import Falconer.ActualShellLiftAmbientJet
import Falconer.ActualShellSpherePhysical
import Falconer.ActualShellReachedSplit

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E V I K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [DecidableEq I] [DecidableEq K]

/-- The actual complex endpoint symbol, with one independently
chosen spatial multiplier and each descriptor's original anchor. -/
def anchoredAngularSymbol (F : FullAnchorTests (I×K) E) (n : ℕ) (s : Finset I)
    (w₀ : DirectionSphere E) (anchor : I→E→K) (m : E→ℂ) : E×E→ℂ :=
  fun z => m z.1 * ((∏ i∈s,F.mask n (i,anchor i z.1) w₀ z.2 :ℝ):ℂ)

def anchoredTestList (s : Finset I) (anchor : I→E→K) (x : E) : Finset (I×K) :=
  s.map ⟨fun i => (i,anchor i x),fun _ _ h => congrArg Prod.fst h⟩

theorem anchoredAngularSymbol_eq_product (F : FullAnchorTests (I×K) E) (n : ℕ) (s : Finset I)
    (w₀ : DirectionSphere E) (anchor : I→E→K) (m : E→ℂ) (x : E) :
    (fun q => anchoredAngularSymbol F n s w₀ anchor m (x,q)) =
      fun q => m x * (F.product n (anchoredTestList s anchor x) w₀ q:ℂ) := by
  funext q
  simp [anchoredAngularSymbol,anchoredTestList,FullAnchorTests.product,Finset.prod_map]

theorem anchoredAngularSymbol_smooth (F : FullAnchorTests (I×K) E) (n : ℕ) (s : Finset I)
    (w₀ : DirectionSphere E) (anchor : I→E→K) (m : E→ℂ) (x : E) :
    ContDiff ℝ ∞ (fun q => anchoredAngularSymbol F n s w₀ anchor m (x,q)) := by
  rw [anchoredAngularSymbol_eq_product]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (F.product_smooth n _ w₀))

/-- At positive child depth the reached factors are constant on
that child since their full anchor lookup equals the fixed child
ancestor. This is an exact product factorization, including the
original spatial multiplier on the remaining symbol. -/
theorem anchoredAngularSymbol_reached_factor (F : FullAnchorTests (I×K) E) (n : ℕ)
    (s r : Finset I) (hr : r⊆s) (w₀ : DirectionSphere E)
    (anchor : I→E→K) (m : E→ℂ) (X : Set E) (k₀ : I→K)
    (hanchor : ∀ i∈r,∀ x∈X,anchor i x=k₀ i) :
    ∀ x∈X, ∀ q,
      anchoredAngularSymbol F n s w₀ anchor m (x,q) =
        ((∏ i∈r,F.mask n (i,k₀ i) w₀ q :ℝ):ℂ) *
        anchoredAngularSymbol F n (s\r) w₀ anchor m (x,q) := by
  intro x hx q
  unfold anchoredAngularSymbol
  have he : (∏ i∈r,F.mask n (i,anchor i x) w₀ q) =
      ∏ i∈r,F.mask n (i,k₀ i) w₀ q :=
    Finset.prod_congr rfl (fun i hi => by rw [hanchor i hi x hx])
  have hprod := Finset.prod_sdiff hr (f:=fun i => F.mask n (i,anchor i x) w₀ q)
  rw [he] at hprod
  rw [←hprod,Complex.ofReal_mul]
  ring

/-- The exact same original full-anchor test passes when the actual
sphere lift of any normalized derivative word is nonzero. The
claim uses nonzero ambient jets rather than closure of good sets. -/
theorem anchoredAngularSymbol_lift_test (F : FullAnchorTests (I×K) E) (n : ℕ) (s : Finset I)
    (w₀ w : DirectionSphere E) (anchor : I→E→K) (m : E→ℂ) (x : E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0) (hL : ∀ t z, L (t,z)=t • e+T z)
    (hη : tsupport η⊆{q | 0<(L.symm q).1})
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ)
    (hne : shellActualSphereLift η L e T word (anchoredAngularSymbol F n s w₀ anchor m) W (x,w)≠0) :
    ∀ i∈s, w∈F.good (n+1) (i,anchor i x) ∧ -w∈F.good (n+1) (i,anchor i x) := by
  have hw : ‖(w:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using w.property
  obtain ⟨j,hj,hJ⟩ := shellActualSphereLift_nonzero_ambient_jet η L e T he ho hL hη word
    (anchoredAngularSymbol F n s w₀ anchor m) W x w hw (anchoredAngularSymbol_smooth F n s w₀ anchor m x) hne
  let inds := anchoredTestList s anchor x
  have hs : ContDiff ℝ ∞ (F.product n inds w₀) := F.product_smooth n inds w₀
  have hj' : iteratedFDeriv ℝ j (F.product n inds w₀) (w:E)≠0 := by
    intro hz
    apply hJ
    rw [anchoredAngularSymbol_eq_product]
    change iteratedFDeriv ℝ j (fun q => m x • ((F.product n inds w₀ q:ℝ):ℂ)) (w:E)=0
    have hC : ContDiff ℝ ∞ (fun q => ((F.product n inds w₀ q:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hs
    rw [iteratedFDeriv_const_smul_apply' (hC.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
    apply norm_eq_zero.mp
    refine le_antisymm ((norm_smul_le (m x) (iteratedFDeriv ℝ j (fun q => ((F.product n inds w₀ q:ℝ):ℂ)) (w:E))).trans ?_) (norm_nonneg _)
    rw [show ‖iteratedFDeriv ℝ j (fun q => ((F.product n inds w₀ q:ℝ):ℂ)) (w:E)‖ =
      ‖iteratedFDeriv ℝ j (F.product n inds w₀) (w:E)‖ from
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left hs.contDiffAt (WithTop.coe_le_coe.mpr le_top),hz,norm_zero,mul_zero]
  intro i hi
  have hi' : (i,anchor i x)∈inds := Finset.mem_map.mpr ⟨i,hi,rfl⟩
  have H := F.product_jet_support_subset n (t:=inds) Subset.rfl w₀ w j hj' (i,anchor i x) hi'
  exact ⟨H,(F.antipodal _ _ _).mpr H⟩
end
end Falconer
