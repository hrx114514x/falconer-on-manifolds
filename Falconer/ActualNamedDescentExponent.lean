import Falconer.ActualNamedDescentCompensate
open scoped BigOperators
namespace Falconer
noncomputable section

/-- The full path/remainder bound in the precise exponent form (E).
The arbitrary negative remainder power and finite path cardinality
are explicitly absorbed and no extra loss is charged to every low step. -/
theorem actual_named_paid_to_raw_exponent
    {R V A E l : ℝ} {q K M : ℕ} {common expensive termLoss err η T : ℝ}
    (hR : 1≤R) (hη : 0≤η) (hterm : 0≤termLoss)
    (hK : (K:ℝ)≤R^η) (herr : 0≤err) (herr' : err≤R^(-T))
    (hT : η≤T) (htwo : 2≤R^η)
    (H : R^(V-2*A)*E≤
      R^((K:ℝ)*common+(M:ℝ)*expensive)*
        (R^(l*(10*q)+termLoss)+(K:ℝ)*(R^(l*(10*q))*err))) :
    E≤R^(2*A-V+(K:ℝ)*common+(M:ℝ)*expensive+l*(10*q)+termLoss+η) := by
  have hp : 0<R := by linarith
  have hsmall : (K:ℝ)*err≤1 := by
    calc
      _ ≤ R^η*R^(-T) := mul_le_mul hK herr' herr (by positivity)
      _ = R^(η-T) := by rw [←Real.rpow_add hp]; congr 1
      _ ≤ 1 := by rw [←Real.rpow_zero R]; exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hsum : R^(l*(10*q)+termLoss)+(K:ℝ)*(R^(l*(10*q))*err)≤
      R^(l*(10*q)+termLoss+η) := by
    calc
      _ = R^(l*(10*q)+termLoss)+R^(l*(10*q))*((K:ℝ)*err) := by ring
      _ ≤ R^(l*(10*q)+termLoss)+R^(l*(10*q))*1 := by gcongr
      _ ≤ R^(l*(10*q)+termLoss)+R^(l*(10*q)+termLoss) := by
        rw [mul_one]
        exact add_le_add_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) _
      _ = 2*R^(l*(10*q)+termLoss) := by ring
      _ ≤ R^η*R^(l*(10*q)+termLoss) := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = _ := by rw [←Real.rpow_add hp]; congr 1; ring
  have H' := H.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [←Real.rpow_add hp] at H'
  have hcancel := mul_le_mul_of_nonneg_left H' (show 0≤R^(2*A-V) by positivity)
  rw [←mul_assoc,←Real.rpow_add hp,show 2*A-V+(V-2*A)=0 by ring,Real.rpow_zero,one_mul,
    ←Real.rpow_add hp] at hcancel
  convert hcancel using 1 <;> ring

/-- The actual six-frame recursion now directly returns the unweighted
raw shell energy exponent, with constants and the error paid once. -/
theorem actual_named_descent_raw_exponent
    {X : Type*} (child : X→Finset X) (energy loss branch : X→ℝ)
    (frame : X→ActualDescentFrame) (kind : X→X→FalconerStep)
    (A : ℕ→ℝ) (l : ℝ) (hLip : ∀ m n : ℕ, m≤n → |A n-A m|≤l*((n:ℝ)-m))
    (q s N : ℕ) (hq : 0<q) (hs : 0<s) (hsq : s≤q) (hl : 0≤l)
    {R err common expensive termLoss η T : ℝ}
    (hR : 1≤R) (herr : 0≤err) (hc : 0≤common) (he : 0≤expensive)
    (henergy : ∀ x, 0≤energy x)
    (hloss : ∀ x, 0≤loss x) (hbranch : ∀ x, 0≤branch x)
    (hcard : ∀ x, ((child x).card:ℝ)≤R^(branch x))
    (hvalid : ∀ x, (frame x).start≤(frame x).finish)
    (hframe : ∀ x y, y∈child x → ActualNamedStep A q s N (frame x) (frame y) (kind x y))
    (hstep : ∀ x, (child x).Nonempty →
      energy x≤(∑ y∈child x, R^(-2*(A (frame y).start-A (frame x).start)+
        actualNamedStepCost A (frame x) (frame y) (kind x y)+loss x)*energy y)+err)
    (hcomplete : ∀ x, (frame x).start+100*q<(frame x).finish→(child x).Nonempty)
    (hterminal : ∀ x, (frame x).finish≤(frame x).start+100*q→energy x≤R^termLoss)
    (hlo : ∀ x y, y∈child x → kind x y=.low → loss x+branch x≤common)
    (hhi : ∀ x y, y∈child x → kind x y≠.low → loss x+branch x≤common+expensive)
    (x : X) (ht0 : (frame x).finish≤N)
    (hη : 0≤η) (hterm : 0≤termLoss) (hT : η≤T) (herr' : err≤R^(-T))
    (htwo : 2≤R^η)
    (hK : (((4*(N/q)+5)+N/s:ℕ):ℝ)≤R^η) :
    let M := 4*(N/q)+5
    let K := M+N/s
    energy x≤R^(2*A (frame x).start-actualFramePotential A l q (frame x)+
      (K:ℝ)*common+(M:ℝ)*expensive+l*(10*q)+termLoss+η) := by
  have H := actual_named_descent_raw_global child energy loss branch frame kind A l hLip
    q s N hq hs hsq hl hR herr hc he henergy hloss hbranch hcard hvalid hframe hstep
    hcomplete hterminal hlo hhi x ht0
  dsimp only [actualFramePaidEnergy] at H ⊢
  exact actual_named_paid_to_raw_exponent hR hη hterm hK herr herr' hT htwo H
/-- Actual non-low and total path bounds from lower rounded block sizes.
The large factor 1/σ multiplies only the vanishing common loss. -/
theorem actual_descent_path_real_bounds {q s N : ℕ} {κ σ : ℝ}
    (hN : 0<N) (hq : 0<q) (hs : 0<s) (hκ : 0<κ) (hσ : 0<σ)
    (hq' : κ*N≤q) (hs' : σ*N≤s) :
    (((4*(N/q)+5):ℕ):ℝ)≤4/κ+5 ∧
    (((4*(N/q)+5+N/s):ℕ):ℝ)≤4/κ+5+1/σ := by
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs
  have Hq : ((N/q:ℕ):ℝ)≤1/κ := by
    refine (Nat.cast_div_le (α:=ℝ)).trans ?_
    apply (div_le_div_iff₀ hqR hκ).2
    nlinarith [hq']
  have Hs : ((N/s:ℕ):ℝ)≤1/σ := by
    refine (Nat.cast_div_le (α:=ℝ)).trans ?_
    apply (div_le_div_iff₀ hsR hσ).2
    nlinarith [hs']
  have hbase : (4:ℝ)*(↑(N/q):ℝ)+5≤4/κ+5 := by
    calc
      _ ≤ 4*(1/κ)+5 := by gcongr
      _ = _ := by ring
  constructor
  · push_cast
    exact hbase
  · push_cast
    exact add_le_add hbase Hs

theorem actual_descent_exponent_budget
    {q s N d : ℕ} {κ σ common expensive η B : ℝ}
    (hN : 0<N) (hq : 0<q) (hs : 0<s) (hκ : 0<κ) (hσ : 0<σ)
    (hq' : κ*N≤q) (hs' : σ*N≤s)
    (hq'' : (q:ℝ)≤κ*N+1)
    (hc : 0≤common) (he : 0≤expensive)
    (hcommon : (4/κ+5+1/σ)*common≤η)
    (hexp : expensive≤B*σ) (hB : 0≤B) :
    let M := 4*(N/q)+5
    let K := M+N/s
    (K:ℝ)*common+(M:ℝ)*expensive+((d:ℝ)/N)*(10*q)+
      ((d:ℝ)*(100*q)/N+4*σ+η)+η ≤
      110*(d:ℝ)*κ+110*(d:ℝ)/N+(4/κ+5)*B*σ+4*σ+3*η := by
  dsimp only
  obtain ⟨hM,hK⟩ := actual_descent_path_real_bounds hN hq hs hκ hσ hq' hs'
  have hco := (mul_le_mul_of_nonneg_right hK hc).trans hcommon
  have hex : (((4*(N/q)+5):ℕ):ℝ)*expensive≤(4/κ+5)*B*σ := by
    calc
      _ ≤ (4/κ+5)*expensive := mul_le_mul_of_nonneg_right hM he
      _ ≤ (4/κ+5)*(B*σ) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have hqR : (q:ℝ)/N≤κ+1/N := by
    apply (div_le_iff₀ (by exact_mod_cast hN : 0<(N:ℝ))).2
    have hne : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    rw [add_mul,div_mul_cancel₀ _ hne]
    exact hq''
  have hqB := mul_le_mul_of_nonneg_left hqR (show 0≤110*(d:ℝ) by positivity)
  have hqB' : 110*(d:ℝ)*((q:ℝ)/N)≤110*(d:ℝ)*κ+110*(d:ℝ)/N := by
    convert hqB using 1 <;> ring
  calc
    _ = ((((4*(N/q)+5+N/s):ℕ):ℝ)*common)+(((4*(N/q)+5):ℕ):ℝ)*expensive+
      110*(d:ℝ)*((q:ℝ)/N)+4*σ+2*η := by ring
    _ ≤ η+(4/κ+5)*B*σ+(110*(d:ℝ)*κ+110*(d:ℝ)/N)+4*σ+2*η := by gcongr
    _ = _ := by ring

/-- Choose the small parameters in the correct order and then take N
large. This pays all fixed terminal and non-low loss terms, leaving the
common subpower parameter free to be chosen after the block sizes. -/
theorem actual_descent_choose_parameters (d : ℕ) {β B : ℝ}
    (hβ : 0<β) (hB : 0≤B) :
    ∃ κ>0, ∃ σ>0, ∃ η>0, σ≤κ/10 ∧ κ≤1/1000 ∧
      ∃ N₀ : ℕ, ∀ N≥N₀, 0<N ∧
      110*(d:ℝ)*κ+110*(d:ℝ)/N+(4/κ+5)*B*σ+4*σ+3*η≤β/4 := by
  let κ := min (1/1000:ℝ) (β/(1760*((d:ℝ)+1)))
  have hκ : 0<κ := lt_min (by norm_num) (by positivity)
  let C := (4/κ+5)*B+4
  have hC : 0<C := by dsimp [C]; positivity
  let σ := min (κ/10) (β/(16*C))
  have hσ : 0<σ := lt_min (by positivity) (by positivity)
  let η := β/96
  have hη : 0<η := by dsimp [η]; positivity
  have hκ' : 110*(d:ℝ)*κ≤β/16 := by
    have HH : κ≤β/(1760*((d:ℝ)+1)) := min_le_right _ _
    have hd := (le_div_iff₀ (by positivity : 0<1760*((d:ℝ)+1))).mp HH
    have haux : κ*(d:ℝ)≤κ*((d:ℝ)+1) := by gcongr <;> linarith
    nlinarith
  have hσ' : C*σ≤β/16 := by
    have HH : σ≤β/(16*C) := min_le_right _ _
    calc
      _ ≤ C*(β/(16*C)) := mul_le_mul_of_nonneg_left HH hC.le
      _ = _ := by field_simp [hC.ne']; ring
  obtain ⟨m,hm⟩ := exists_nat_gt (3520*(d:ℝ)/β+1)
  refine ⟨κ,hκ,σ,hσ,η,hη,min_le_left _ _,min_le_left _ _,m,?_⟩
  intro N hN
  have hmN : (m:ℝ)≤N := by exact_mod_cast hN
  have hN' : 0<(N:ℝ) := by
    have hbase : 0≤3520*(d:ℝ)/β := by positivity
    linarith
  have hNpos : 0<N := by exact_mod_cast hN'
  have hNloss : 110*(d:ℝ)/N≤β/32 := by
    apply (div_le_iff₀ hN').2
    have hNm : 3520*(d:ℝ)/β≤N := by linarith
    have hh := (div_le_iff₀ hβ).mp hNm
    nlinarith
  have hσ'' : (4/κ+5)*B*σ+4*σ≤β/16 := by
    convert hσ' using 1 <;> dsimp [C] <;> ring
  refine ⟨hNpos,?_⟩
  dsimp [η]
  linarith only [hκ',hσ'',hNloss,hβ]

end
end Falconer
