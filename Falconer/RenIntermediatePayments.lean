import Falconer.RenUniformSubpower
import Falconer.RenScalarWeightedMixed
import Falconer.RenSliceTransfer

namespace Falconer
noncomputable section

/-- All losses in the intermediate slicing proof depend only on the
single original loss x=δ^-ε, and on fixed dimension, scalar exponent,
support bound and the fixed number j of generated scalar stages.
The principal δ^-q and δ^-2q factors have been separated exactly. -/
structure RenIntermediatePayments where
  sep : ℝ
  H : ℕ
  Pair : ℝ
  M : ℝ
  W : ℝ
  K : ℝ
  C₀ : ℝ
  C₁ : ℝ
  ρ : ℝ
  C₂ : ℝ
  C₃ : ℝ
  C₄ : ℝ
  Cgood : ℝ
  Cprofile : ℝ
  Cplate : ℝ
  Cfinal : ℝ
  Cinterval : ℝ
  Csep : ℝ

def renIntermediatePayments (d j : ℕ) (τ B x : ℝ) : RenIntermediatePayments :=
  let sep := x^(-4/τ)
  let H := ⌈max 2 (8*(B+1)/sep)⌉₊
  let Pair := (d:ℝ)*(35*7)^(d-1)*sep^(-((d-1:ℕ):ℝ))
  let M : ℝ := ((2*H+1)^(d-1)*(2*H+1)^(d-1):ℕ)
  let W : ℝ := ((2*(2*H+2)+1)^(d-1):ℕ)
  let C₀ := x^3*Pair
  let K := 1+x^3*C₀*M+W*x*(1+x*C₀*M)
  let K' := (2:ℝ)^d*K
  let C₁ := x*C₀*M*(16*K'^2)
  let ρ := 1/(C₁*x^2)
  let D := renSliceDilationCost d H
  let C₂ := 2*C₀*x*(3:ℝ)^d*D/ρ^2
  let C₃ := D*((2:ℝ)^d*4096*K'^8)*((d:ℝ)+1)^d*x
  let C₄ := renSliceRuzsaCost d^8*D^3*renSliceDilationCost d 0^4*C₃^9*C₂^8
  let Clow := C₁*x*(3:ℝ)^d*D
  let Cgood := 1+(H:ℝ)^2+renSliceRuzsaCost d*C₄^2*Clow^2+
    renSliceRuzsaCost d^3*renSliceDilationCost d (H^2)*C₄^4*Clow^4
  let Cmass := 4*x/ρ^2
  let invLip := max 1 ((2*B)^3/(sep*sep))
  let Cprofile := x*Cmass*(2*invLip)^τ
  let Cplate := Pair*C₁*x^5
  let Cfinal := (3:ℝ)^d*D^2*renSliceRuzsaCost d^2*renSliceDilationCost d 2^2*
    (renGeneratedIntervalBudget d j Cgood)^2*C₄
  ⟨sep,H,Pair,M,W,K,C₀,C₁,ρ,C₂,C₃,C₄,Cgood,Cprofile,Cplate,Cfinal,4*B/sep^2,2/sep⟩

theorem ren_subpower_natceil {ι : Type*} {f : ℕ→(ι→ℝ)→ℝ} (hf : renUniformSubpower f) :
    renUniformSubpower (fun n x=>(⌈f n x⌉₊:ℝ)) := by
  intro η hη
  obtain ⟨ε,hε,N,hN⟩ := ren_subpower_pair hf (ren_subpower_add hf (ren_subpower_const 1 (by norm_num))) η hη
  refine ⟨ε,hε,N,?_⟩
  intro n hn x hx
  obtain ⟨hf,hf1⟩ := hN n hn x hx
  exact ⟨hf.1.trans (Nat.le_ceil _),(Nat.ceil_lt_add_one ((Real.rpow_nonneg (renDepthRadius_pos n).le _).trans hf.1)).le.trans hf1.2⟩

theorem ren_subpower_dilation {ι : Type*} (d : ℕ) (H : ℕ→(ι→ℝ)→ℕ)
    (hH : renUniformSubpower (fun n x=>(H n x:ℝ))) :
    renUniformSubpower (fun n x=>renSliceDilationCost d (H n x)) := by
  simp only [renSliceDilationCost,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  exact ren_subpower_mul (ren_subpower_pow
    (ren_subpower_add (ren_subpower_mul (ren_subpower_const 2 (by norm_num))
      (ren_subpower_add hH (ren_subpower_const 1 (by norm_num)))) (ren_subpower_const 7 (by norm_num))) d)
    (ren_subpower_const _ (by positivity))

theorem ren_subpower_scalar_iter {ι : Type*} (d j : ℕ) {K : ℕ→(ι→ℝ)→ℝ} (hK : renUniformSubpower K) :
    renUniformSubpower (fun n x=>renScalarIterBudget d (K n x) j) := by
  induction j with
  | zero => exact hK
  | succ j ih =>
    unfold renScalarIterBudget renScalarNext
    exact ren_subpower_mul (ren_subpower_const _ (by unfold renScalarFactor; positivity)) (ren_subpower_pow ih _)

theorem ren_subpower_generated_budget {ι : Type*} (d j : ℕ) {K : ℕ→(ι→ℝ)→ℝ} (hK : renUniformSubpower K) :
    renUniformSubpower (fun n x=>renGeneratedIntervalBudget d j (K n x)) := by
  change renUniformSubpower (fun n x=>renScalarIterBudget d (K n x) (j+2))
  exact ren_subpower_scalar_iter d (j+2) hK

end
end Falconer
