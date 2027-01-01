import Falconer.RenNiceDegree
import Falconer.RenSamplingEventual
import Falconer.RenFurstExponent

/-! Uniform loss budgets for the actual nice-configuration selection.
The logarithmic degree-class loss is paid explicitly before the
dual-Furstenberg gain is invoked. -/
namespace Falconer
noncomputable section
open Classical Set Finset Filter

/-- The number of nonempty degree bins is ≤1+K*N under a power bound
on the true original number of tube labels. -/
theorem ren_nice_log_card (m N K : ℕ) (hm : (m:ℝ)≤((2:ℝ)^N)^(K:ℝ)) :
    Nat.log 2 m+1≤K*N+1 := by
  have hh : m≤2^(K*N) := by
    rw [Real.rpow_natCast,← pow_mul,Nat.mul_comm] at hm
    exact_mod_cast hm
  rw [← Nat.log_pow (by norm_num : 1<2) (K*N)]
  exact Nat.add_le_add_right (Nat.log_mono_right hh) _

/-- One scale cutoff pays all constants in the graph sample and the
actual equal-degree selection. Point loss 8u becomes 10u after
the degree-class logarithm; local tube loss 9u becomes 10u. -/
theorem ren_eventual_nice_slack (q u ε K : ℝ)
    (hq : 0≤q) (hu : 0<u) (hε : 10*u<ε) (hK : 1≤K) :
    ∃ N₀ : ℕ, ∀ N≥N₀,
      let R := (2:ℝ)^N
      ∀ m : ℕ, (m:ℝ)≤K*R^(2*q+u) →
        (K*((Nat.log 2 m+1:ℕ):ℝ)*R^(8*u)≤R^ε) ∧
        (2*K*R^(9*u)≤R^ε) ∧
        (m:ℝ)<R^(2*q+ε) := by
  let J : ℕ := ⌈2*q+2*u⌉₊
  have hJ : 2*q+2*u≤(J:ℝ) := Nat.le_ceil _
  let A : ℝ := K*(1+(J:ℝ)/Real.log 2)*(1+u⁻¹)
  have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hJ0 : 0≤(J:ℝ):=Nat.cast_nonneg _
  let Ntarget := max (max K (2*K)) A
  have hev := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    ((tendsto_rpow_atTop hu).eventually_ge_atTop Ntarget)
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 N₀,?_⟩
  intro N hN R m hm
  have hR1 : 1<R := by dsimp [R]; exact one_lt_pow₀ (by norm_num) (by omega : N≠0)
  have hR : 0<R := by linarith
  have hbig : Ntarget≤R^u := hN₀ N ((le_max_right _ _).trans hN)
  have hKbig : K≤R^u := (le_max_left _ _).trans ((le_max_left _ _).trans hbig)
  have h2Kbig : 2*K≤R^u := (le_max_right _ _).trans ((le_max_left _ _).trans hbig)
  have hAbig : A≤R^u := (le_max_right _ _).trans hbig
  have hm' : (m:ℝ)≤R^(J:ℝ) := by
    calc
      _ ≤ _ := hm
      _ ≤ R^u*R^(2*q+u) := mul_le_mul_of_nonneg_right hKbig (Real.rpow_nonneg hR.le _)
      _ = R^(2*q+2*u) := by rw [← Real.rpow_add hR]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1.le hJ
  have hbin : ((Nat.log 2 m+1:ℕ):ℝ)≤(J:ℝ)*N+1 := by
    exact_mod_cast ren_nice_log_card m N J hm'
  have hlog : (J:ℝ)*N+1≤(1+(J:ℝ)/Real.log 2)*(1+Real.log R) := by
    dsimp [R]
    rw [Real.log_pow]
    have he : (J:ℝ)/Real.log 2*((N:ℝ)*Real.log 2)=(J:ℝ)*N := by field_simp <;> ring
    have hnn : 0≤(N:ℝ)*Real.log 2 := by positivity
    have hnn' : 0≤(J:ℝ)/Real.log 2 := by positivity
    nlinarith
  have hpay : K*((Nat.log 2 m+1:ℕ):ℝ)≤R^(2*u) := by
    calc
      _ ≤ K*((1+(J:ℝ)/Real.log 2)*(1+Real.log R)) :=
        mul_le_mul_of_nonneg_left (hbin.trans hlog) (by linarith)
      _ ≤ K*((1+(J:ℝ)/Real.log 2)*((1+u⁻¹)*R^u)) := by
        gcongr
        exact renFurst_log_payment hR1.le hu
      _ = A*R^u := by dsimp [A]; ring
      _ ≤ R^u*R^u := mul_le_mul_of_nonneg_right hAbig (Real.rpow_nonneg hR.le _)
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ R^(2*u)*R^(8*u) := mul_le_mul_of_nonneg_right hpay (Real.rpow_nonneg hR.le _)
      _ = R^(10*u) := by rw [← Real.rpow_add hR]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1.le hε.le
  · calc
      _ ≤ R^u*R^(9*u) := mul_le_mul_of_nonneg_right h2Kbig (Real.rpow_nonneg hR.le _)
      _ = R^(10*u) := by rw [← Real.rpow_add hR]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1.le hε.le
  · calc
      _ ≤ _ := hm
      _ ≤ R^u*R^(2*q+u) := mul_le_mul_of_nonneg_right hKbig (Real.rpow_nonneg hR.le _)
      _ = R^(2*q+2*u) := by rw [← Real.rpow_add hR]; congr 1; ring
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hR1 (by linarith)

/-- The exact nice selection preserves any family of nonnegative
weighted geometric tests. Input bounds use original point and tube
counts at the sampling loss powers; outputs have the desired Ren
exponent ε and a strictly small original-labelled tube count. -/
theorem ren_eventual_nice_tests {X Y I J : Type*} [DecidableEq X] [DecidableEq Y]
    (q u ε K : ℝ) (hq : 0≤q) (hu : 0<u)
    (hε : 10*u<ε) (hK : 1≤K) :
    ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (P : Finset X) (T : Finset Y) (F : X → Finset Y)
        (hP : P.Nonempty) (hF : ∀ p∈P,(F p).Nonempty ∧ F p⊆T),
      let R := (2:ℝ)^N
      (T.card:ℝ)≤K*R^(2*q+u) →
      ∀ (ball : I → Set X) (test : X → J → Set Y) (a : I → ℝ) (b : J → ℝ),
        (∀ i, 0≤a i) → (∀ j, 0≤b j) →
        (∀ i, (((P.filter fun p => p∈ball i).card:ℝ))≤K*R^(8*u)*P.card*a i) →
        (∀ p∈P, ∀ j, (((F p).filter fun t => t∈test p j).card:ℝ)≤K*R^(9*u)*(F p).card*b j) →
      ∃ (P' : Finset X) (F' : X → Finset Y) (M : ℕ),
        P'.Nonempty ∧ P'⊆P ∧ 0<M ∧
        (∀ p∈P', (F' p).Nonempty ∧ F' p⊆F p ∧ (F' p).card=M) ∧
        P'.biUnion F' ⊆ T ∧
        ((P'.biUnion F').card:ℝ)<R^(2*q+ε) ∧
        (∀ i, (((P'.filter fun p => p∈ball i).card:ℝ))≤R^ε*P'.card*a i) ∧
        (∀ p∈P', ∀ j, (((F' p).filter fun t => t∈test p j).card:ℝ)≤R^ε*M*b j) := by
  classical
  obtain ⟨N₀,hN₀⟩ := ren_eventual_nice_slack q u ε K hq hu hε hK
  refine ⟨N₀,?_⟩
  intro N hN P T F hP hF R hT ball test a b ha hb hball htest
  obtain ⟨hpointloss,htubeloss,hsmall⟩ := hN₀ N hN T.card hT
  obtain ⟨P',F',M,hP',hsub,hM,hPsize,hF',hT',_⟩ := ren_nice_dyadic_degree P T F hP hF
  refine ⟨P',F',M,hP',hsub,hM,?_,hT',?_,?_,?_⟩
  · intro p hp
    obtain ⟨hsub',hc,_⟩ := hF' p hp
    exact ⟨Finset.card_pos.mp (hc.symm ▸ hM),hsub',hc⟩
  · exact (show ((P'.biUnion F').card:ℝ)≤T.card
      by exact_mod_cast Finset.card_le_card hT').trans_lt hsmall
  · intro i
    have hPsize' : (P.card:ℝ)≤((Nat.log 2 T.card+1:ℕ):ℝ)*P'.card := by exact_mod_cast hPsize
    calc
      _ ≤ (((P.filter fun p => p∈ball i).card:ℝ)) :=
        by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ ≤ _ := hball i
      _ ≤ K*R^(8*u)*(((Nat.log 2 T.card+1:ℕ):ℝ)*P'.card)*a i := by gcongr; exact ha i
      _ = (K*((Nat.log 2 T.card+1:ℕ):ℝ)*R^(8*u))*P'.card*a i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpointloss (Nat.cast_nonneg _)) (ha i)
  · intro p hp j
    obtain ⟨hsub',hc,hdeg⟩ := hF' p hp
    have hdeg' : ((F p).card:ℝ)≤2*(M:ℝ) := by exact_mod_cast hdeg.le
    calc
      _ ≤ (((F p).filter fun t => t∈test p j).card:ℝ) :=
        by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub')
      _ ≤ _ := htest p (hsub hp) j
      _ ≤ K*R^(9*u)*(2*(M:ℝ))*b j := by gcongr; exact hb j
      _ = (2*K*R^(9*u))*M*b j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htubeloss (Nat.cast_nonneg _)) (hb j)

end
end Falconer
